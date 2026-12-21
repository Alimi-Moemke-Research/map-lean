/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestScaleRound
public import MAP.ForestStrict
public import MAP.Segment
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Combining the scales for a free forest

The segment count applies after choosing a basic point of no greater
value. Monotonicity then gives the same estimate for an arbitrary
starting vector.
-/

@[expose] public section
namespace MAP.Forest

open Finset MAP.ForestScales MAP.BasicPoint MAP.TightRows

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E} {x : E → ℝ}

noncomputable def costBound (L k : ℝ) : ℝ :=
  3 / 2 * L + 3 * √((3 * L + (L - k)) * (L - k)) + 9 / 2 * (L - k)

theorem costBound_mono {k L M : ℝ} (hk : 0 ≤ k) (hL : k ≤ L) (h : L ≤ M) :
    costBound L k ≤ costBound M k := by
  have ha : 3 * L + (L - k) ≤ 3 * M + (M - k) := by linarith
  have hb : (3 * L + (L - k)) * (L - k) ≤ (3 * M + (M - k)) * (M - k) :=
    mul_le_mul ha (sub_le_sub_right h _) (sub_nonneg.mpr hL) (by linarith)
  unfold costBound
  linarith only [Real.sqrt_le_sqrt hb,h]

omit [DecidableEq E] in
theorem IsForest.lower (h : IsForest G) (n : 2 ≤ Fintype.card V)
    (hx : G.LPFeasible x) : ((parts G).card : ℝ) ≤ ∑ e, x e := by
  have hz : 0 ≤ internalMass G x :=
    sum_nonneg fun _ _ => sum_nonneg fun e _ => (hx.1 e).1
  linarith only [h.budget n hx,hz,Nat.cast_nonneg (α := ℝ) (branching G)]

/-- A fixed vector satisfying the fractional column estimate admits a
solution at the claimed price. The better of the two scales suffices. -/
theorem IsForest.bound_of_columns (h : IsForest G) (n : 2 ≤ Fintype.card V)
    (hx : G.LPFeasible x) {R : Finset E} (hR : R ⊆ terminalLinks G)
    (hsmall : (∑ e ∈ R, x e) ≤ internalMass G x / 2)
    (hrank : ((columns x (terminalLinks G) R).card : ℝ) ≤
      3 * (parts G).card + 2 * branching G) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (Q.card : ℝ) ≤ costBound (∑ e, x e) (parts G).card := by
  by_cases ht : ∑ e, x e < ((parts G).card : ℝ) + 1/2
  · obtain ⟨Q,hQ,hc⟩ := h.strict_below_half n hx ht
    have hc' : 2 * (Q.card : ℝ) + 1 ≤ 3 * (parts G).card := by exact_mod_cast hc
    refine ⟨Q,hQ,?_⟩
    unfold costBound
    linarith only [hc',h.lower n hx,
      Real.sqrt_nonneg ((3 * (∑ e, x e) + ((∑ e, x e) - (parts G).card)) *
        ((∑ e, x e) - (parts G).card))]
  let L := ∑ e, x e
  let k := ((parts G).card : ℝ)
  have hξ : 0 < L - k := by
    unfold L k
    linarith only [ht]
  obtain ⟨r,hr,_,hprice⟩ := forest_bound (L := L) (k := k) (ξ := L-k)
    hR (fun e _ => hx.1 e) hsmall hrank (Nat.cast_nonneg _)
    (internalLinks_le (G := G) (fun e => (hx.1 e).1)) (h.budget n hx)
    (by ring) (Nat.cast_nonneg _) hξ
  obtain ⟨P,hP,h₁⟩ := h.single_scale n hx hr
  obtain ⟨Q,hQ,h₂⟩ := h.single_scale n hx (by omega : 1 ≤ 2*r)
  have hb := hprice _ _ h₁ h₂
  rcases le_total (P.card : ℝ) Q.card with he | he
  · rw [min_eq_left he] at hb
    exact ⟨P,hP,hb⟩
  · rw [min_eq_right he] at hb
    exact ⟨Q,hQ,hb⟩

/-- The forest bound of Theorem E.2 for any feasible boxed vector. -/
theorem IsForest.sublinear_bound (h : IsForest G) (n : 2 ≤ Fintype.card V)
    (hx : G.LPFeasible x) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (Q.card : ℝ) ≤ costBound (∑ e, x e) (parts G).card := by
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  obtain ⟨y,hy,hcut,hcost,hb⟩ := exists_basis_box G 2 r (fun _ => 1) x
    (fun _ => zero_le_one) hx.1 ((safe_two G x).mpr hx.2)
  have hp : G.LPFeasible y := ⟨hy,(safe_two G y).mp hcut⟩
  obtain ⟨R,hR,hm,hc⟩ := MAP.Segment.count G y r h hp hb
  obtain ⟨Q,hQ,hq⟩ := h.bound_of_columns n hp hR hm hc
  simp only [one_mul] at hcost
  exact ⟨Q,hQ,hq.trans (costBound_mono (Nat.cast_nonneg _) (h.lower n hp) hcost)⟩

/-- The same estimate in terms of the value L and its excess ξ. -/
theorem IsForest.forest_bound (h : IsForest G) (n : 2 ≤ Fintype.card V)
    (hx : G.LPFeasible x) :
    let L := ∑ e, x e
    let ξ := L - (parts G).card
    ∃ Q : Finset E, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 3 / 2 * L + 3 * √((3 * L + ξ) * ξ) + 9 / 2 * ξ :=
  h.sublinear_bound n hx

end MAP.Forest
