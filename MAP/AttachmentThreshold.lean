/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The threshold for reducing the number of triangles

These comparisons use the hypothetical objective values after dropping
triangles with both transfer identities preserved. They make no assumption
that a modification achieving those values exists.
-/

@[expose] public section
namespace MAP.Attachment

open MAP.Lower

/-- Deleting r contributions changes the sign test for 42/31 by r. -/
theorem threshold {k : ℕ} (hk : 2 ≤ k) (r : ℝ)
    (hp : 0 < fractionalCost k - 3 / 2 * r) :
    42 / 31 < ((integralCost k : ℝ) - 2 * r) / (fractionalCost k - 3 / 2 * r) ↔
      (13 + 14 * (-1/2 : ℝ)^k) / 3 < r := by
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 31) hp]
  constructor <;> intro h <;> linarith only [h,cost_deficit hk]

theorem four_at_three :
    42 / 31 < ((integralCost 3 : ℝ) - 2 * 4) / (fractionalCost 3 - 3 / 2 * 4) := by
  norm_num [integralCost,fractionalCost]

theorem five_from_four {k : ℕ} (hk : 4 ≤ k) :
    42 / 31 < ((integralCost k : ℝ) - 2 * 5) / (fractionalCost k - 3 / 2 * 5) := by
  have hb : -1 / 2 ≤ (-1/2 : ℝ)^k := by
    have := (p_bounds k).1
    unfold p at this
    linarith
  have hp : 0 < fractionalCost k - 3 / 2 * 5 := by
    have h : (4 : ℝ) ≤ k := by exact_mod_cast hk
    unfold fractionalCost
    linarith
  rw [threshold (by omega : 2 ≤ k) 5 hp]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := (p_bounds j).2
  unfold p at h
  rw [pow_add]
  norm_num
  linarith

end MAP.Attachment
