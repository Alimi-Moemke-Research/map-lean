/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Charging and balancing for positive costs of bounded ratio

The unit and fractional supports are J and D. The proof takes as inputs
the rank and component-cut bounds for the unit-edge skeleton, the two
rounding guarantees, and a finite distribution with prescribed marginals
on the half-links. It derives the bounded-cost estimate for the cheaper
outcome. This file does not construct the distribution or the algorithms.
-/

@[expose] public section
namespace MAP.BoundedPrices

open Finset

variable {E I : Type} (J D : Finset E) (x c : E → ℝ) {k b : ℕ} {R : ℝ}

noncomputable def above : ℝ := ∑ e ∈ D, c e * max (x e - 1 / 2) 0

noncomputable def below : ℝ := ∑ e ∈ D, c e * max (1 / 2 - x e) 0

noncomputable def value : ℝ := (∑ e ∈ J, c e) + ∑ e ∈ D, c e * x e

/-- Here k counts the components and b the bridges. Natural subtraction
implements the positive part in the fractional support bound. -/
theorem rank_deficit (hx : ∀ e ∈ D, 0 ≤ x e)
    (hrank : D.card ≤ b + (2 * k - 3))
    (hcut : 2 ≤ k → (k : ℝ) ≤ ∑ e ∈ D, x e) :
    (D.card : ℝ) / 2 - (∑ e ∈ D, x e) ≤ (b : ℝ) / 2 := by
  by_cases hk : 2 ≤ k
  · have hn : D.card ≤ b + 2 * k := by omega
    have hr : (D.card : ℝ) ≤ b + 2 * (k : ℝ) := by exact_mod_cast hn
    linarith only [hr,hcut hk]
  · have hn : D.card ≤ b := by omega
    have hr : (D.card : ℝ) ≤ (b : ℝ) := by exact_mod_cast hn
    linarith only [hr,sum_nonneg hx]

private theorem unit_cost (hj : ∀ e ∈ J, 1 ≤ c e) :
    (J.card : ℝ) ≤ ∑ e ∈ J, c e := by
  simpa using (sum_le_sum hj)

private theorem hinge (y : ℝ) :
    max (1 / 2 - y) 0 = 1 / 2 - y + max (y - 1 / 2) 0 := by
  rcases le_total y (1/2) with h | h
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
    ring
  · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
    ring

/-- The weighted mass below one half is bounded by the cost ratio
times half of the first algorithm's saving. -/
theorem rank_to_deviation (hR : 1 ≤ R) (hj : ∀ e ∈ J, 1 ≤ c e)
    (hd : ∀ e ∈ D, 1 ≤ c e ∧ c e ≤ R)
    (hx : ∀ e ∈ D, 0 ≤ x e) (hb : b ≤ J.card)
    (hrank : D.card ≤ b + (2 * k - 3))
    (hcut : 2 ≤ k → (k : ℝ) ≤ ∑ e ∈ D, x e) :
    below D x c ≤ R * ((∑ e ∈ J, c e) + 2 * above D x c) / 2 := by
  have h₁ := rank_deficit D x hx hrank hcut
  have h₂ : (b : ℝ) ≤ ∑ e ∈ J, c e := (Nat.cast_le.mpr hb).trans (unit_cost J c hj)
  have h₃ : (∑ e ∈ D, max (x e - 1/2) 0) ≤ above D x c := by
    refine sum_le_sum fun e he => ?_
    exact le_mul_of_one_le_left (le_max_right _ _) (hd e he).1
  calc
    _ ≤ ∑ e ∈ D, R * max (1 / 2 - x e) 0 :=
      sum_le_sum fun e he => mul_le_mul_of_nonneg_right (hd e he).2 (le_max_right _ _)
    _ = R * ((D.card : ℝ) / 2 - (∑ e ∈ D, x e) + ∑ e ∈ D, max (x e - 1/2) 0) := by
      rw [← mul_sum]
      simp_rw [hinge]
      rw [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
      ring
    _ ≤ R * (((∑ e ∈ J, c e) + 2 * above D x c) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,h₃]) (by linarith only [hR])
    _ = _ := by ring

/-- Cost decomposition around one half on the fractional support. -/
theorem value_hinges :
    value J D x c = (∑ e ∈ J, c e) + (∑ e ∈ D, c e) / 2 +
      above D x c - below D x c := by
  have he (e : E) : c e * x e = c e * (1/2) + c e * max (x e - 1/2) 0 -
      c e * max (1/2 - x e) 0 := by
    rw [hinge]
    ring
  unfold value above below
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul]
  ring

/-- Reserving all entries at least one half saves g over twice the LP. -/
theorem first_charge :
    (∑ e ∈ J, c e) + (∑ e ∈ D, c e * min 1 (2 * x e)) =
      2 * value J D x c - ((∑ e ∈ J, c e) + 2 * above D x c) := by
  have he (e : E) : c e * min 1 (2 * x e) =
      2 * (c e * x e) - 2 * (c e * max (x e - 1/2) 0) := by
    rcases le_total (x e) (1/2) with h | h
    · rw [min_eq_right (by linarith),max_eq_right (by linarith)]
      ring
    · rw [min_eq_left (by linarith),max_eq_left (by linarith)]
      ring
  unfold value above
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← mul_sum]
  ring

/-- The marginal estimate requires neither independence nor a bound on
the support size. The indices in the support have strictly positive mass. -/
theorem marginal_bound [DecidableEq E] (S : Finset I) (p : I → ℝ) (P : I → Finset E)
    {α : ℝ} (hp : ∀ i ∈ S, 0 < p i) (hs : ∑ i ∈ S, p i = 1)
    (hsub : ∀ i ∈ S, P i ⊆ D)
    (hm : ∀ e ∈ D, (∑ i ∈ S, if e ∈ P i then p i else 0) = α) :
    ∃ i ∈ S, (∑ e ∈ P i, c e) ≤ α * ∑ e ∈ D, c e := by
  have hne : S.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sum_empty] at hs
    exact zero_ne_one hs
  have hexp : (∑ i ∈ S, p i * ∑ e ∈ P i, c e) =
      ∑ i ∈ S, p i * (α * ∑ e ∈ D, c e) := by
    calc
      _ = ∑ i ∈ S, ∑ e ∈ D, (if e ∈ P i then p i else 0) * c e := by
        refine sum_congr rfl fun i hi => ?_
        simp only [ite_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr (hsub i hi),mul_sum]
      _ = α * ∑ e ∈ D, c e := by
        rw [sum_comm,mul_sum]
        refine sum_congr rfl fun e he => ?_
        rw [← sum_mul,hm e he]
      _ = _ := by rw [← sum_mul,hs,one_mul]
  obtain ⟨i,hi,hle⟩ := exists_le_of_sum_le hne hexp.le
  exact ⟨i,hi,le_of_mul_le_mul_left hle (hp i hi)⟩

/-- Weight the first guarantee by 13R-7 and the second by 16. The two
terms involving g cancel exactly. -/
theorem balance {L g a d : ℝ} (hR : 1 ≤ R) (ha : a ≤ 2 * L - g)
    (hd : d ≤ 13/8 * L + (13 * R - 7) / 16 * g) :
    min a d ≤ (2 - 6 / (13 * R + 9)) * L := by
  have hp : 0 < 13 * R + 9 := by linarith only [hR]
  have h₁ := mul_le_mul_of_nonneg_left ((min_le_left a d).trans ha)
    (show 0 ≤ 13 * R - 7 by linarith only [hR])
  have h₂ := (min_le_right a d).trans hd
  rw [sub_mul,div_mul_eq_mul_div,le_sub_comm,div_le_iff₀ hp]
  linarith only [h₁,h₂]

/-- Accounting for the two algorithms. The first charge includes all
unit edges. In the second algorithm Z is the cost of the extra copies
purchased at demand four. -/
theorem combined_charge (hR : 1 ≤ R) (hj : ∀ e ∈ J, 1 ≤ c e)
    (hd : ∀ e ∈ D, 1 ≤ c e ∧ c e ≤ R)
    (hx : ∀ e ∈ D, 0 ≤ x e) (hb : b ≤ J.card)
    (hrank : D.card ≤ b + (2 * k - 3))
    (hcut : 2 ≤ k → (k : ℝ) ≤ ∑ e ∈ D, x e)
    {a d Z : ℝ}
    (ha : a ≤ (∑ e ∈ J, c e) + ∑ e ∈ D, c e * min 1 (2 * x e))
    (hz : Z ≤ 4 * above D x c)
    (hdcost : d ≤ (∑ e ∈ J, c e) + Z + 13/16 * ((∑ e ∈ D, c e) - Z)) :
    min a d ≤ (2 - 6 / (13 * R + 9)) * value J D x c := by
  have hu : 0 ≤ ∑ e ∈ J, c e := (Nat.cast_nonneg _).trans (unit_cost J c hj)
  have hB := rank_to_deviation J D x c hR hj hd hx hb hrank hcut
  rw [first_charge] at ha
  apply balance hR ha
  linarith only [value_hinges J D x c,hu,hB,hz,hdcost]

/-- From rank, cut, and rounding certificates to the bounded-ratio
guarantee. Here T consists of the fractional edges promoted to unit
value. Each remaining fractional edge occurs with marginal 13/16. -/
theorem bounded_prices [DecidableEq E] (hR : 1 ≤ R) (hj : ∀ e ∈ J, 1 ≤ c e)
    (hd : ∀ e ∈ D, 1 ≤ c e ∧ c e ≤ R)
    (hx : ∀ e ∈ D, 0 ≤ x e) (hb : b ≤ J.card)
    (hrank : D.card ≤ b + (2 * k - 3))
    (hcut : 2 ≤ k → (k : ℝ) ≤ ∑ e ∈ D, x e)
    {a : ℝ} (ha : a ≤ (∑ e ∈ J, c e) + ∑ e ∈ D, c e * min 1 (2 * x e))
    (T : Finset E) (ht : T ⊆ D) (hz : (∑ e ∈ T, c e) ≤ 4 * above D x c)
    (S : Finset I) (p : I → ℝ) (P : I → Finset E)
    (hp : ∀ i ∈ S, 0 < p i) (hs : ∑ i ∈ S, p i = 1)
    (hsub : ∀ i ∈ S, P i ⊆ D \ T)
    (hm : ∀ e ∈ D \ T, (∑ i ∈ S, if e ∈ P i then p i else 0) = 13/16) :
    ∃ i ∈ S, min a ((∑ e ∈ J, c e) + (∑ e ∈ T, c e) + ∑ e ∈ P i, c e)
      ≤ (2 - 6 / (13 * R + 9)) * value J D x c := by
  obtain ⟨i,hi,hprice⟩ := marginal_bound (D \ T) c S p P hp hs hsub hm
  rw [sum_sdiff_eq_sub ht] at hprice
  refine ⟨i,hi,combined_charge J D x c hR hj hd hx hb hrank hcut ha hz ?_⟩
  exact add_le_add le_rfl hprice

end MAP.BoundedPrices
