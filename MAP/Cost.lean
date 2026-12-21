/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! # The cost argument for the ear algorithm -/

@[expose] public section
namespace MAP

/-- A form of the potential comparison without truncated subtraction.
Here n counts inactive blocks and h counts their representatives. -/
theorem payment {n n' h h' ν ν' t u : ℕ}
    (blocks : n = n' + t) (reps : h = h' + u)
    (loss : ν + 1 ≤ ν' + u) (small : ν' ≤ h') :
    (n' + h' - ν') + (t + 1) ≤ n + h - ν := by
  omega

/-- The matching after deleting a root representative has size r.
Deleting k further representatives loses at most k edges. -/
theorem initial_bound {m z k h r ν : ℕ}
    (hcount : h + k + 1 = m + z)
    (perfect : 2 * r + 1 = m + z)
    (retained : r ≤ ν + k) (hm : 1 ≤ m) :
    2 * (m - 1 + h - ν) + 3 ≤ 3 * m + z := by
  omega

/-- Abstract telescoping over a run, with t i new blocks on ear i. -/
theorem total_ear_cost (φ t : ℕ → ℕ) (k : ℕ)
    (step : ∀ i < k, φ (i + 1) + (t i + 1) ≤ φ i) :
    φ k + ∑ i ∈ Finset.range k, (t i + 1) ≤ φ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih fun i hi => step i (by omega)
    have last := step k (by omega)
    rw [Finset.sum_range_succ]
    omega

/-- Combine the two independent preparations. All costs and counts are natural.
The LP value may be any real number satisfying the two bounds. -/
theorem combine_budgets {m z flex ears repairs : ℕ} {L : ℝ}
    (copies : (z : ℝ) ≤ L - m + 1)
    (flexible : (flex : ℝ) ≤ L - m)
    (bought : 2 * ears + 3 ≤ 3 * m + z)
    (added : repairs ≤ 1 + flex) :
    2 * ((ears + repairs : ℕ) : ℝ) ≤ 3 * L := by
  have he : 2 * (ears : ℝ) + 3 ≤ 3 * (m : ℝ) + z := by exact_mod_cast bought
  have hr : (repairs : ℝ) ≤ 1 + (flex : ℝ) := by exact_mod_cast added
  rw [Nat.cast_add]
  linarith

end MAP
