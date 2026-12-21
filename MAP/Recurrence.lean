/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The tight fractional rows of the caterpillar

The same positive sequence, read in reverse, gives the multipliers
of the averaged inequalities in Lemma 7.1.
-/

@[expose] public section
namespace MAP.Lower

open Finset

/-- Total mass of the paid links starting at the i-th leaf. -/
noncomputable def p (i : ℕ) : ℝ := (2 + (-1 / 2) ^ i) / 3

@[simp] theorem p_zero : p 0 = 1 := by norm_num [p]

theorem p_succ (i : ℕ) : p (i + 1) = 1 - p i / 2 := by
  rw [p,p,pow_succ]
  ring

theorem p_bounds (i : ℕ) : 1 / 2 ≤ p i ∧ p i ≤ 1 := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [p_succ]
    constructor <;> linarith

theorem p_pos (i : ℕ) : 0 < p i := lt_of_lt_of_le (by norm_num) (p_bounds i).1

theorem p_le_one (i : ℕ) : p i ≤ 1 := (p_bounds i).2

/-- The contribution of all original links to the fractional objective. -/
theorem sum_p (k : ℕ) :
    (∑ i ∈ range (k + 1), p i) = 2 * (k : ℝ) / 3 + 8 / 9 + (-1 / 2) ^ k / 9 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ,ih,p,pow_succ,Nat.cast_succ]
    ring

end MAP.Lower
