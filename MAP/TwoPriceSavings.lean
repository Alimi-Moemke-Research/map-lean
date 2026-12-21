/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing the two savings

The first choice removes at least one third of all labels, the second
at least one third of the labels in the high price class. Weight the
two lower bounds by b and b minus a, respectively.
-/

@[expose] public section
namespace MAP.Backend

open Finset

theorem two_price_savings {E : Type} [DecidableEq E] (S B D₁ D₂ D : Finset E)
    (c : E → ℝ) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hB : B ⊆ S)
    (hc : ∀ e ∈ S, c e = if e ∈ B then b else a)
    (h₁ : D₁ ⊆ S) (h₂ : D₂ ⊆ B)
    (hn : S.card ≤ 3 * D₁.card) (hm : B.card ≤ 3 * D₂.card)
    (hd₁ : (∑ e ∈ D₁, c e) ≤ ∑ e ∈ D, c e)
    (hd₂ : (∑ e ∈ D₂, c e) ≤ ∑ e ∈ D, c e) :
    (∑ e ∈ S, c e) - (∑ e ∈ D, c e) ≤
      (5 * b - 3 * a) / (3 * (2 * b - a)) * (∑ e ∈ S, c e) := by
  have hw : (∑ e ∈ S, c e) = a * S.card + (b - a) * B.card := by
    calc
      _ = ∑ e ∈ S, (a + if e ∈ B then b - a else 0) := by
        refine sum_congr rfl fun e he => ?_
        rw [hc _ he]
        split <;> ring
      _ = _ := by
        rw [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr hB]
        simp only [sum_const,nsmul_eq_mul]
        ring
  have hb : 0 < b := ha.trans_le hab
  have hl : a * S.card ≤ 3 * ∑ e ∈ D, c e := by
    have hc₁ : (∑ _e ∈ D₁, a) ≤ ∑ e ∈ D₁, c e := by
      refine sum_le_sum fun e he => ?_
      rw [hc _ (h₁ he)]
      split
      · exact hab
      · exact le_rfl
    rw [sum_const,nsmul_eq_mul] at hc₁
    have hn' : (S.card : ℝ) ≤ 3 * D₁.card := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left hn' ha.le,hc₁,hd₁]
  have hh : b * B.card ≤ 3 * ∑ e ∈ D, c e := by
    have hc₂ : (∑ _e ∈ D₂, b) = ∑ e ∈ D₂, c e := by
      exact sum_congr rfl fun e he => by rw [hc _ (hB (h₂ he)),ite_eq_left (h₂ he)]
    rw [sum_const,nsmul_eq_mul] at hc₂
    have hm' : (B.card : ℝ) ≤ 3 * D₂.card := by exact_mod_cast hm
    linarith only [mul_le_mul_of_nonneg_left hm' hb.le,hc₂,hd₂]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by linarith only [ha,hab] : 0 < 3 * (2 * b - a))).mpr
  linarith only [mul_le_mul_of_nonneg_left hl hb.le,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hab),congrArg (b * ·) hw]

end MAP.Backend
