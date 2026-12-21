/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleSavings
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix F: one calculation for the two cycle cutoffs

Write q = 1/r. A short cycle costs at most 8/9 - 3q after subtracting
its share of the variance. Only the cases of two and three pairs
need the quadratic estimate. The component and rank bounds use the
same q throughout.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset
open CycleSavings (variance variance_nonneg variance_lower buyCharge)

variable {E C : Type} {q : ℝ}

/-- The common short-cycle estimate. No upper length hypothesis is needed. -/
theorem short_loss (hq : 1/9 ≤ q) (hq' : q ≤ 1/7)
    (z : E → ℝ) (A : Finset E) (lo : 2 ≤ A.card) :
    min 1 ((∑ e ∈ A, z e) / 2) - q * A.card ≤ (8/9 - 3*q) + variance z A / 3 := by
  by_cases hi : 4 ≤ A.card
  · have h : (4 : ℝ) ≤ A.card := by exact_mod_cast hi
    have hm := mul_le_mul_of_nonneg_left h (show 0 ≤ q by linarith only [hq])
    linarith only [hm,hq,variance_nonneg z A,min_le_left (1 : ℝ) ((∑ e ∈ A, z e) / 2)]
  have hv := variance_lower z A
  let p := ∑ e ∈ A, z e
  have hs := sq_nonneg (p - 2)
  change min 1 (p / 2) - q * (A.card : ℝ) ≤ _
  change (p - (A.card : ℝ) / 3) ^ 2 ≤ _ at hv
  have hc : A.card = 2 ∨ A.card = 3 := by omega
  rcases hc with h | h <;> rw [h] at hv ⊢ <;>
    norm_num only [Nat.cast_ofNat] at hv ⊢ <;>
    rcases le_total 1 (p / 2) with hp | hp
  all_goals
    first | rw [min_eq_left hp] | rw [min_eq_right hp]
    linarith only [hs,hv,hp,hq']

/-- Half the increase in price relative to the free matching. -/
def priceChange (q : ℝ) (a d : ℕ) (p : ℝ) : ℝ :=
  (2 - 2*q) * d + q * ((a : ℝ) + d) - p/2

private theorem component_price {k : ℕ} (hq : 1/9 ≤ q) (hq' : q ≤ 1/7)
    (hk : 1 ≤ q * ((k : ℝ) + 1)) (z : E → ℝ) (A : Finset E) (a d : ℕ)
    (hcard : A.card = a + d) (ha : 1 ≤ a) (hcycle : d = 0 → 2 ≤ a) :
    buyCharge d (∑ e ∈ A, z e) ≤ priceChange q a d (∑ e ∈ A, z e) +
      (if d = 0 ∧ a ≤ k then 8/9 - 3*q else 0) + variance z A / 3 := by
  have hv := variance_nonneg z A
  have hq0 : 0 ≤ q := by linarith only [hq]
  by_cases hd : d = 0
  · subst d
    rw [Nat.add_zero] at hcard
    let p := ∑ e ∈ A, z e
    have hbuy : buyCharge 0 p = min 1 (p/2) - p/2 := by
      unfold buyCharge
      split
      · rename_i h
        rw [min_eq_right (by linarith only [h.2]),sub_self]
      · rename_i h
        have he : 2 ≤ p := le_of_not_gt fun hlt => h ⟨rfl,hlt⟩
        rw [min_eq_left (by linarith only [he])]
        simp
    rw [hbuy,priceChange,Nat.cast_zero]
    by_cases h : a ≤ k
    · have hc := short_loss hq hq' z A (hcard.symm ▸ hcycle rfl)
      rw [hcard] at hc
      rw [ite_eq_left ⟨rfl,h⟩]
      unfold p
      linarith only [hc]
    · have hhigh : (k : ℝ) + 1 ≤ a := by exact_mod_cast Nat.lt_iff_add_one_le.mp (lt_of_not_ge h)
      have hqa := hk.trans (mul_le_mul_of_nonneg_left hhigh hq0)
      rw [ite_eq_right (fun he => h he.2)]
      unfold p
      linarith only [hqa,hv,min_le_left (1 : ℝ) ((∑ e ∈ A, z e) / 2)]
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hdq := mul_le_mul_of_nonneg_left hd1 (show 0 ≤ 1 - q by linarith only [hq'])
    have haq := mul_le_mul_of_nonneg_left ha1 hq0
    simp only [buyCharge,priceChange,hd,false_and,ite_false]
    linarith only [hv,hdq,haq]

/-- Every cycle spends variance on its own labels only. -/
theorem sum_price {k : ℕ} (hq : 1/9 ≤ q) (hq' : q ≤ 1/7)
    (hk : 1 ≤ q * ((k : ℝ) + 1)) (z : E → ℝ) (A : Finset E) (S : Finset C)
    (J : C → Finset E) (a d : C → ℕ)
    (hsub : ∀ i ∈ S, J i ⊆ A) (hdis : (↑S : Set C).PairwiseDisjoint J)
    (hcard : ∀ i ∈ S, (J i).card = a i + d i) (ha : ∀ i ∈ S, 1 ≤ a i)
    (hcycle : ∀ i ∈ S, d i = 0 → 2 ≤ a i) :
    (∑ i ∈ S, buyCharge (d i) (∑ e ∈ J i, z e)) ≤
      (∑ i ∈ S, priceChange q (a i) (d i) (∑ e ∈ J i, z e)) +
      ((S.filter (fun i => d i = 0 ∧ a i ≤ k)).card : ℝ) * (8/9 - 3*q) +
      variance z A / 3 := by
  classical
  have hlocal := sum_le_sum (s := S) fun i hi =>
    component_price hq hq' hk z (J i) (a i) (d i) (hcard i hi) (ha i hi) (hcycle i hi)
  have hsum : (∑ i ∈ S, variance z (J i)) ≤ variance z A := by
    unfold variance
    rw [← sum_biUnion hdis]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro e he
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he
    exact hsub i hi hei
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hlocal
  apply hlocal.trans
  apply add_le_add_right
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right hsum (by norm_num)

/-- Shift the coefficient of the external mass in the rank bound.
The change is nonpositive, and external mass is at least m. -/
theorem price_saving (hq' : q ≤ 1/7) (z : E → ℝ) (A : Finset E) (m : ℕ)
    (hrank : A.card + 3 ≤ 3 * m) (hmass : (m : ℝ) ≤ ∑ e ∈ A, z e) :
    (2*q)/3 * (∑ e ∈ A, z e) - (∑ e ∈ A, z e ^ 2) / 3 + variance z A / 3 ≤
      -((1 - 6*q) * m + 1)/9 := by
  have h := mul_le_mul_of_nonneg_left hmass (sub_nonneg.mpr hq')
  linarith only [CycleSavings.rank_saving z A m hrank hmass, h]

end MAP.CycleJoin
