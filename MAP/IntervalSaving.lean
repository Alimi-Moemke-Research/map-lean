/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.PrefixPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing prefix trials

For each set T of remaining labels, the prefix of the same size has at
least the cost of T. On that prefix one trial deletes at least a third
of its labels. Charging the deletion to the best trial leaves a set
with at most two thirds as many labels.
-/

@[expose] public section
namespace MAP.Half

open Finset

theorem interval_saving {E : Type} [DecidableEq E] (S : Finset E) (c : E → ℝ)
    {a R D : ℝ} (ha : 0 < a) (hr : 1 ≤ R) (hd : 0 ≤ D)
    (hc : ∀ e ∈ S, a ≤ c e ∧ c e ≤ R * a)
    (hstep : ∀ T ⊆ S, T.Nonempty → ∃ A ⊆ S, A.card = T.card ∧
      (∑ e ∈ T, c e) ≤ (∑ e ∈ A, c e) ∧
      ∃ U ⊆ A, A.card ≤ 3 * U.card ∧ (∑ e ∈ U, c e) ≤ D)
    (j : ℕ) :
    (∑ e ∈ S, c e) ≤ (j + 3 * R * (2/3)^j) * D := by
  have hr0 : 0 ≤ R := zero_le_one.trans hr
  have hstart : a * S.card ≤ 3 * D := by
    by_cases hn : S.Nonempty
    · obtain ⟨A,hA,hsize,_,U,hU,hthird,hbest⟩ := hstep S (Subset.refl _) hn
      have hl : a * U.card ≤ ∑ e ∈ U, c e := by
        simpa only [sum_const,nsmul_eq_mul,mul_comm] using
          (sum_le_sum (s := U) fun e he => (hc e (hA (hU he))).1)
      rw [hsize] at hthird
      have hs : (S.card : ℝ) ≤ 3 * U.card := by exact_mod_cast hthird
      linarith only [mul_le_mul_of_nonneg_left hs ha.le,hl,hbest]
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero]
      positivity
  have aux (i : ℕ) (T : Finset E) (ht : T ⊆ S) :
      (∑ e ∈ T, c e) ≤ i * D + R * a * (2/3)^i * T.card := by
    induction i generalizing T with
    | zero =>
      simpa only [Nat.cast_zero,pow_zero,zero_mul,mul_zero,zero_add,mul_one,sum_const,nsmul_eq_mul,
        mul_comm] using (sum_le_sum (s := T) fun e he => (hc e (ht he)).2)
    | succ i ih =>
      by_cases hn : T.Nonempty
      · obtain ⟨A,hA,hsize,hcmp,U,hU,hthird,hbest⟩ := hstep T ht hn
        have hred : ((A \ U).card : ℝ) ≤ 2/3 * T.card := by
          have h : 3 * (A \ U).card ≤ 2 * T.card := by
            rw [card_sdiff_of_subset hU]
            omega
          have hh : 3 * ((A \ U).card : ℝ) ≤ 2 * T.card := by exact_mod_cast h
          linarith only [hh]
        have hr' := mul_le_mul_of_nonneg_left hred
          (show (0 : ℝ) ≤ R * a * (2/3)^i by positivity)
        have hrest := ih (A \ U) (sdiff_subset.trans hA)
        rw [← sum_sdiff hU] at hcmp
        rw [Nat.cast_succ,pow_succ]
        linarith only [hcmp,hbest,hrest,hr']
      · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
        positivity
  have h := mul_le_mul_of_nonneg_left hstart
    (show (0 : ℝ) ≤ R * (2/3)^j by positivity)
  linarith only [aux j S (Subset.refl _),h]

end MAP.Half
