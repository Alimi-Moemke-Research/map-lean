/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparseRounds
public import SparseHit
public import SparseFinish
public import SparseSelect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A polynomial algorithm for Theorem D.1

At each threshold the algorithm makes the first purchase, covers the
designated three-edge cuts, makes the second purchase, and rounds a
half-integral vector. Comparing these outputs with a graph-only solution
gives a single list meeting every finite averaging bound.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset MAP.Sparse Turing.MultiTapeTM

set_option maxHeartbeats 850000

def atThreshold (I : Input) (p : Face.Point) (q : ℕ) : List ℕ :=
  let A := three I p q
  let Z := hit I p q A
  finish I p q A Z (second I p q A Z)

theorem atThreshold_time :
    ComputableInPolyTime (fun z : (Input × Face.Point) × ℕ =>
      atThreshold z.1.1 z.1.2 z.2) encThreshold encNames := by
  have t := ComputableInPolyTime.id' (encIn := encThreshold)
  have a := t.prod three_polytime
  have b := a.prod (hit_polytime.comp a)
  have y := finish_polytime.comp (b.prod (second_polytime.comp b))
  dsimp only [Function.comp_def] at y
  exact y

theorem atThreshold_spec : ThresholdSpec atThreshold := by
  intro I p q h hi hp hd hx hq
  let A := three I p q
  let Z := hit I p q A
  let R := second I p q A Z
  obtain ⟨ha,h3,hcost⟩ := three_spec I p q h hp hd hx hq
  obtain ⟨hz,hh,hb⟩ := hit_spec I p q A h hi hp hd hx hq h3
  obtain ⟨hr,hc,hcut⟩ := second_spec I p q A Z h hp hd hx hq ha h3 hz hh
  obtain ⟨hn,hk,hf,hy⟩ := finish_spec I p q A Z R h hp hd hx hq ha hcost hz hr hc hcut
  refine ⟨hn,hk,hf,?_⟩
  have ht : 0 < 1 / (q : ℝ) := by
    have : 0 < q := by omega
    positivity
  have ht' : 1 / (q : ℝ) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  have hc' := charge_bound (network I h) (Face.decode I h p) _ hi hx ht ht'
  simp only [atThreshold,A,Z,R,div_eq_mul_inv,mul_inv_rev] at hb hy hc' ⊢
  linarith only [hy,hb,hc']

def solve := solveWith atThreshold

/-- All indices refer to the same output. There is no averaging parameter
in the input to the machine. -/
theorem sparse_polytime :
    ComputableInPolyTime solve (encProd encInput Face.encPoint) encNames ∧
    ∀ (I : Input) (h : Valid I) (p : Face.Point), (network I h).IsInstance →
      p.1.length = I.2.2.length → 0 < p.2 → (network I h).LPFeasible (Face.decode I h p) →
      let G := network I h
      let x := Face.decode I h p
      let ys := solve (I,p)
      ys.Nodup ∧ (∀ k ∈ ys, k ∈ I.2.2.map Prod.fst) ∧
        G.Feasible (selection I.2.2 ys) ∧
        ∀ n : ℕ, 0 < n →
          (ys.length : ℝ) ≤ 13 / 9 * (∑ e, x e) + P G x +
            32 * (∑ e, x e) / n + 10 * (2 : ℝ) ^ (n + 2) * excess G x :=
  ⟨solveWith_polytime _ atThreshold_time,fun I h p => solveWith_spec _ atThreshold_spec I p h⟩

open Filter Topology

/-- The little-o estimate of Theorem D.1 for the lengths actually returned
by the polynomial algorithm on a sequence of rational inputs. -/
theorem sparse_sequence (I : ℕ → Input) (p : ℕ → Face.Point)
    (h : ∀ i, Valid (I i)) (hi : ∀ i, (network (I i) (h i)).IsInstance)
    (hp : ∀ i, (p i).1.length = (I i).2.2.length) (hd : ∀ i, 0 < (p i).2)
    (hx : ∀ i, (network (I i) (h i)).LPFeasible (Face.decode (I i) (h i) (p i))) :
    let G := fun i => network (I i) (h i)
    let x := fun i => Face.decode (I i) (h i) (p i)
    let L := fun i => ∑ e, x i e
    Tendsto (fun i => excess (G i) (x i) / L i) atTop (𝓝 0) →
      ∃ err : ℕ → ℝ, Tendsto (fun i => err i / L i) atTop (𝓝 0) ∧
        ∀ i, ((solve (I i,p i)).length : ℝ) ≤
          13 / 9 * L i + P (G i) (x i) + err i := by
  intro G x L ht
  exact limit_bound (L := L) (ξ := fun i => excess (G i) (x i))
    (I := fun i => (solve (I i,p i)).length) (P := fun i => P (G i) (x i))
    (fun i => (lp_bounds (hi i) (hx i)).1)
    (fun i => (lp_bounds (hi i) (hx i)).2.2.1) ht
    (fun i => (sparse_polytime.2 _ _ _ (hi i) (hp i) (hd i) (hx i)).2.2.2)

end MAP.Backend.Thin
