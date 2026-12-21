/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleDegrees
public import MAP.CycleSumsBase
public import MAP.EightPairs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Decomposing the join comparison over active components

A component with no paid label has neither missing matching edges nor
surplus join labels. It contributes zero to either choice of prices.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (J : Finset (F ⊕ E)) (z : E → ℝ)

theorem sum_surplus (hp : ∀ v, (incidence G.free v).card = 1)
    (hj : Join.IsJoin (ends G) univ J) :
    (∑ i : cls G J, surplus G J (vertices G J i)) = J.card - Fintype.card F := by
  have he := sum_congr (s₁ := univ) rfl (fun i _ =>
    (piece G J i).paid_count G J _ hp hj)
  rw [sum_add_distrib,sum_omitted,sum_paid] at he
  have := card_toLeft_add_card_toRight (u := J)
  have := card_le_univ J.toLeft
  omega

private def charge (w r : ℝ) (a d : ℕ) (p : ℝ) := w * d + ((a : ℝ) + d) / r - p / 2

private theorem sum_charge (hp : ∀ v, (incidence G.free v).card = 1)
    (hj : Join.IsJoin (ends G) univ J) (w r : ℝ) :
    (∑ i ∈ active G J, charge w r (omitted G J (vertices G J i))
      (surplus G J (vertices G J i)) (∑ e ∈ paid G J (vertices G J i), z e)) =
    charge w r (Fintype.card F - J.toLeft.card) (J.card - Fintype.card F)
      (∑ e ∈ J.toRight, z e) := by
  let c (i : cls G J) := charge w r (omitted G J (vertices G J i))
    (surplus G J (vertices G J i)) (∑ e ∈ paid G J (vertices G J i), z e)
  have ha : (∑ i ∈ active G J, c i) = ∑ i, c i := by
    refine sum_subset (subset_univ _) ?_
    intro i hi hn
    have hz : paid G J (vertices G J i) = ∅ := by
      exact not_nonempty_iff_eq_empty.mp (fun h => hn (mem_filter.mpr ⟨hi,h⟩))
    have hh := (piece G J i).paid_count G J _ hp hj
    rw [hz,card_empty] at hh
    have ho : omitted G J (vertices G J i) = 0 := by omega
    have hs : surplus G J (vertices G J i) = 0 := by omega
    simp [c,charge,ho,hs,hz]
  change (∑ i ∈ active G J, c i) = _
  rw [ha]
  simp only [c,charge,sum_sub_distrib,sum_add_distrib,div_eq_mul_inv,← sum_mul,← mul_sum,
    ← Nat.cast_sum,sum_surplus G J hp hj,sum_omitted,sum_paid_mass]

theorem sum_charge_six (hp : ∀ v, (incidence G.free v).card = 1)
    (hj : Join.IsJoin (ends G) univ J) :
    (∑ i ∈ active G J, CycleSavings.joinCharge (omitted G J (vertices G J i))
      (surplus G J (vertices G J i)) (∑ e ∈ paid G J (vertices G J i), z e)) =
    CycleSavings.joinCharge (Fintype.card F - J.toLeft.card) (J.card - Fintype.card F)
      (∑ e ∈ J.toRight, z e) :=
  sum_charge G J z hp hj (12 / 7) 7

theorem sum_charge_eight (hp : ∀ v, (incidence G.free v).card = 1)
    (hj : Join.IsJoin (ends G) univ J) :
    (∑ i ∈ active G J, EightPairs.joinCharge (omitted G J (vertices G J i))
      (surplus G J (vertices G J i)) (∑ e ∈ paid G J (vertices G J i), z e)) =
    EightPairs.joinCharge (Fintype.card F - J.toLeft.card) (J.card - Fintype.card F)
      (∑ e ∈ J.toRight, z e) :=
  sum_charge G J z hp hj (16 / 9) 9

end MAP.CycleJoin
