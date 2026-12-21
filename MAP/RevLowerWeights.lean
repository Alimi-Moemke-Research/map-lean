/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Caterpillar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Backwards multipliers for the caterpillar

The same point minimizes every weighted objective with coefficients in
[1/2,1]. For unit weights, the multipliers are positive, so equality
fixes every entry. The argument works also at k = 0.
-/

@[expose] public section
namespace MAP.Lower
open Finset

variable {k : ℕ} {w f g : ℕ → ℝ}

/-- Starting at index i, unwind n steps of the backwards recurrence. -/
noncomputable def backwards (w : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => w i - backwards w (i+1) n / 2

/-- Dual coefficient of the averaged row at i, with zero boundary at k+1. -/
noncomputable def multiplier (k : ℕ) (w : ℕ → ℝ) (i : ℕ) :=
  backwards w i (k+1-i)

theorem multiplier_end (k : ℕ) (w : ℕ → ℝ) : multiplier k w (k+1) = 0 := by
  simp [multiplier, backwards]

theorem multiplier_step {i : ℕ} (hi : i ≤ k) (w : ℕ → ℝ) :
    multiplier k w i = w i - multiplier k w (i+1) / 2 := by
  unfold multiplier
  rw [show k+1-i = k+1-(i+1)+1 by omega, backwards]

theorem multiplier_bounds (hw : ∀ i ≤ k, 1/2 ≤ w i ∧ w i ≤ 1) (i : ℕ) :
    0 ≤ multiplier k w i ∧ multiplier k w i ≤ 1 := by
  suffices ∀ n j, j+n ≤ k+1 →
      0 ≤ backwards w j n ∧ backwards w j n ≤ 1 by
    by_cases hi : i ≤ k+1
    · exact this (k+1-i) i (by omega)
    simp [multiplier, Nat.sub_eq_zero_of_le (by omega : k+1 ≤ i), backwards]
  intro n
  induction n with
  | zero => intro j _; simp [backwards]
  | succ n ih =>
    intro j he
    obtain ⟨hl,hu⟩ := ih (j+1) (by omega)
    obtain ⟨ha,hb⟩ := hw j (by omega)
    rw [backwards]
    constructor <;> linarith

/-- The averaged row slack in terms of deviations from the tight solution. -/
noncomputable def averaged (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => y 0
  | i+1 => y (i+1) + y i / 2

/-- Summation by parts cancels the contribution from each preceding row. -/
theorem multiplier_identity (k : ℕ) (w y : ℕ → ℝ) :
    ∑ i ∈ range (k+1), w i * y i =
      ∑ i ∈ range (k+1), multiplier k w i * averaged y i := by
  have aux (n : ℕ) (hn : n ≤ k) :
      ∑ i ∈ range (n+1), w i * y i =
        (∑ i ∈ range (n+1), multiplier k w i * averaged y i) +
        multiplier k w (n+1) * y n / 2 := by
    induction n with
    | zero =>
      simp only [sum_range_succ, sum_range_zero, zero_add, averaged, multiplier_step (Nat.zero_le k) w]
      ring
    | succ n ih =>
      rw [sum_range_succ _ (n+1), sum_range_succ _ (n+1), ih (by omega),
        averaged, multiplier_step hn w]
      ring
  simpa only [multiplier_end, zero_mul, zero_div, add_zero] using aux k le_rfl

noncomputable def deviation (f g : ℕ → ℝ) (i : ℕ) := f i + g i - p i

theorem CaterpillarRows.averaged_nonneg (hr : CaterpillarRows k f g)
    {i : ℕ} (hi : i ≤ k) : 0 ≤ averaged (deviation f g) i := by
  cases i with
  | zero => simpa [averaged, deviation] using sub_nonneg.mpr hr.2.1
  | succ i =>
    obtain ⟨ha,hb⟩ := hr.2.2 i hi
    rw [averaged, deviation, deviation]
    linarith only [ha,hb,p_succ i]

/-- The weighted version of Lemma 7.1. -/
theorem CaterpillarRows.weighted_lower (hr : CaterpillarRows k f g)
    (hw : ∀ i ≤ k, 1/2 ≤ w i ∧ w i ≤ 1) :
    ∑ i ∈ range (k+1), w i * p i ≤ ∑ i ∈ range (k+1), w i * (f i + g i) := by
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  change 0 ≤ ∑ i ∈ range (k+1), w i * deviation f g i
  rw [multiplier_identity]
  exact sum_nonneg fun i hi => mul_nonneg (multiplier_bounds hw i).1
    (hr.averaged_nonneg (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem CaterpillarRows.weighted_optimum (hr : CaterpillarRows k f g)
    (hw : ∀ i ≤ k, 1/2 ≤ w i ∧ w i ≤ 1) :
    ∑ i ∈ range (k+1), w i * (optimalF k i + optimalG k i) ≤
      ∑ i ∈ range (k+1), w i * (f i + g i) := by
  simpa only [optimal_sum] using hr.weighted_lower hw

theorem CaterpillarRows.reverse_lower (hr : CaterpillarRows k f g) :
    (∑ i ∈ range (k+1), p i) ≤ caterpillarCost k f g := by
  simpa only [one_mul, caterpillarCost] using
    hr.weighted_lower (w := fun _ => 1) (by intro i hi; norm_num)

theorem CaterpillarRows.reverse_unique (hr : CaterpillarRows k f g)
    (hc : caterpillarCost k f g ≤ ∑ i ∈ range (k+1), p i) (i : ℕ) (hi : i ≤ k) :
    f i = optimalF k i ∧ g i = optimalG k i := by
  let w : ℕ → ℝ := fun _ => 1
  have hw : ∀ j ≤ k, 1/2 ≤ w j ∧ w j ≤ 1 := by intro j hj; norm_num [w]
  have hp (j : ℕ) (hj : j ≤ k) : 0 < multiplier k w j := by
    rw [multiplier_step hj]
    change 0 < 1 - multiplier k w (j+1) / 2
    linarith only [(multiplier_bounds hw (j+1)).2]
  have hz : ∑ j ∈ range (k+1), multiplier k w j * averaged (deviation f g) j = 0 := by
    rw [← multiplier_identity]
    simp only [w,one_mul,deviation,sum_sub_distrib]
    exact sub_eq_zero.mpr (le_antisymm hc hr.reverse_lower)
  have ht (j : ℕ) (hj : j ≤ k) : averaged (deviation f g) j = 0 := by
    have he := (sum_eq_zero_iff_of_nonneg (fun a ha =>
      mul_nonneg (multiplier_bounds hw a).1
        (hr.averaged_nonneg (Nat.le_of_lt_succ (mem_range.mp ha))))).mp hz j
      (mem_range.mpr (Nat.lt_succ_of_le hj))
    exact (mul_eq_zero.mp he).resolve_left (hp j hj).ne'
  have he (j : ℕ) (hj : j ≤ k) : f j + g j = p j := by
    induction j with
    | zero => exact sub_eq_zero.mp (ht 0 hj)
    | succ j ih =>
      have h := ht (j+1) hj
      rw [averaged,deviation,deviation,ih (by omega),sub_self,zero_div,add_zero] at h
      exact sub_eq_zero.mp h
  rcases hi.eq_or_lt with rfl | h
  · simp only [optimalF,optimalG,lt_self_iff_false,ite_false,hr.1,and_true]
    linarith only [he i le_rfl,hr.1]
  · obtain ⟨ha,hb⟩ := hr.2.2 i h
    rw [optimalF,optimalG,ite_eq_left h,ite_eq_left h]
    constructor <;> linarith only [ha,hb,he i hi,he (i+1) h,p_succ i]

end MAP.Lower
