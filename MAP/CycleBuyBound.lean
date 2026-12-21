/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleEar
public import MAP.CyclePieces
public import MAP.CycleCounts
public import MAP.CycleDegrees
public import MAP.CycleProtect
public import MAP.CycleSavings
public import MAP.CycleContractLift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Cost of the purchased join components and residual ears

Contract the kept components simultaneously. For each of them the local
purchases plus the repair budget cost one unit per pair plus the surplus.
The quotient block count drops by the number of pairs minus one and its
surviving mass excludes the purchased links.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph MAP.CycleSavings MAP.Contraction

set_option synthInstance.maxSize 1024

private theorem combine_cost {C : Type} (S : Finset C) (d : C → ℕ) (p : C → ℝ)
    (n b : C → ℕ) (U R m : ℝ) (q t : ℕ)
    (hcost : ∀ i ∈ S, (b i : ℝ) = (n i : ℝ) / 2 + d i)
    (he : (t : ℝ) ≤ m - (∑ i ∈ S, ((n i : ℝ) / 2 - 1)) + R / 2 + (U - m))
    (hm : R ≤ U - ∑ i ∈ S, p i)
    (hl : q ≤ t + ∑ i ∈ S, b i) :
    (q : ℝ) ≤ 3 / 2 * U + ∑ i ∈ S, ((d i : ℝ) + 1 - p i / 2) := by
  have hh : (q : ℝ) ≤ (t : ℝ) + ∑ i ∈ S, (b i : ℝ) := by exact_mod_cast hl
  have hs : (∑ i ∈ S, (b i : ℝ)) = (∑ i ∈ S, ((n i : ℝ) / 2 - 1)) +
      (∑ i ∈ S, ((d i : ℝ) + 1 - p i / 2)) + (∑ i ∈ S, p i) / 2 := by
    rw [div_eq_mul_inv,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    linarith only [hcost i hi]
  linarith only [he,hm,hh,hs]

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (z : E → ℝ) (J : Finset (F ⊕ E))

omit [DecidableEq F] in
private theorem cost_of_piece (D : Finset V) (h : Piece G J D)
    (hp : ∀ v, (incidence G.free v).card = 1)
    (hc : (paid G J D).card = omitted G J D + surplus G J D) :
    (((paid G J D).card + (taken G J D).card : ℕ) : ℝ) =
      (D.card : ℝ) / 2 + surplus G J D := by
  have hsum : ((paid G J D).card + (taken G J D).card : ℕ) =
      (pairs G D).card + surplus G J D := by
    have := taken_le G J D
    unfold omitted at hc
    omega
  rw [hsum,h.count G J D hp]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- Purchase precisely the components in S. Each contributes its
surplus, plus one for the new block, less half its purchased mass. -/
private theorem buy_all (hi : G.IsInstance) (hp : ∀ v, (incidence G.free v).card = 1)
    (hz : ∀ e, 0 ≤ z e) (hb : G.CutBounds z) (hj : Join.IsJoin (ends G) univ J)
    (S : Finset (cls G J)) :
    ∃ Q, G.Feasible Q ∧ (Q.card : ℝ) ≤ 3 / 2 * (∑ e, z e) +
      ∑ i ∈ S, ((surplus G J (vertices G J i) : ℝ) + 1 -
        (∑ e ∈ paid G J (vertices G J i), z e) / 2) := by
  let D := vertices G J
  let P := fun i => paid G J (D i)
  let B := fun i => taken G J (D i)
  have hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j) :=
    fun _ _ _ _ h => vertices_disjoint G J h
  have hn : ∀ i ∈ S, (D i).Nonempty := fun i _ => (piece G J i).ne
  have hf : ∀ i ∈ S, edgeCut G.free (D i) = ∅ := fun i _ => (piece G J i).free
  obtain ⟨Q',hQ',hcost⟩ := ear G z hi hz hb (collapse S D)
    (collapse_surjective S D hd hn) (live_singleton G S D hd hf)
  obtain ⟨Q,hQ,hq⟩ := simultaneous_lift G S D P B hi.2.2
    (fun i _ => Piece.protect G J (D i) (piece G J i) hp hj) hQ'
  have hm := collapsed_mass G S D P z hd (fun _ _ _ _ h => paid_disjoint G J h)
    (fun _ _ _ h => (mem_inside.mp h).2) hz
  have he : (Fintype.card V : ℝ) - (Fintype.card F : ℝ) = Fintype.card F := by
    rw [perfect_card G hp,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [collapsed_blocks_real G S D hp hd hn hf,he] at hcost
  refine ⟨Q,hQ,?_⟩
  exact combine_cost S (fun i => surplus G J (D i)) (fun i => ∑ e ∈ P i, z e)
    (fun i => (D i).card) (fun i => (P i).card + (B i).card)
    (∑ e, z e) _ _ Q.card Q'.card
    (fun i _ => cost_of_piece G J (D i) (piece G J i) hp
      (Piece.paid_count G J (D i) (piece G J i) hp hj)) hcost hm hq

/-- Drop exactly the zero-surplus components of mass below two.
This gives the ear inequality in the short-cycle savings bound. -/
theorem buy_bound (hi : G.IsInstance) (hp : ∀ v, (incidence G.free v).card = 1)
    (hz : ∀ e, 0 ≤ z e) (hb : G.CutBounds z) (hj : Join.IsJoin (ends G) univ J)
    (S : Finset (cls G J)) :
    ∃ Q, G.Feasible Q ∧ (Q.card : ℝ) ≤ 3 / 2 * (∑ e, z e) +
      ∑ i ∈ S, buyCharge (surplus G J (vertices G J i))
        (∑ e ∈ paid G J (vertices G J i), z e) := by
  let d := fun i => surplus G J (vertices G J i)
  let p := fun i => ∑ e ∈ paid G J (vertices G J i), z e
  let K := S.filter (fun i => ¬ (d i = 0 ∧ p i < 2))
  obtain ⟨Q,hQ,hcost⟩ := buy_all G z J hi hp hz hb hj K
  have he : (∑ i ∈ S, buyCharge (d i) (p i)) =
      ∑ i ∈ K, ((d i : ℝ) + 1 - p i / 2) := by
    unfold K
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : d i = 0 ∧ p i < 2
    · rw [buyCharge,ite_eq_left h,ite_eq_right (not_not.mpr h)]
    · rw [buyCharge,ite_eq_right h,ite_eq_left h]
  refine ⟨Q,hQ,?_⟩
  change (Q.card : ℝ) ≤ 3 / 2 * (∑ e, z e) + ∑ i ∈ S, buyCharge (d i) (p i)
  rw [he]
  exact hcost

end MAP.CycleJoin
