/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LowerCost
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Attaining assignments on the expanded matching instances

The fractional point splits each of the first k rows equally and
assigns one half to each triangle edge. The integral set takes every
f-link and the two triangle edges incident to corner zero.
-/

@[expose] public section
namespace MAP.Lower

open Finset

/-- The fractional assignment on the entire paid label set. -/
noncomputable def fractionalPoint (k : ℕ) : Paid k → ℝ
  | .inl (.inl i) => optimalF k i.val
  | .inl (.inr i) => optimalG k i.val
  | .inr _ => 1 / 2

/-- In each triangle, discard the edge opposite corner zero. -/
def integralSet (k : ℕ) : Finset (Paid k) :=
  univ.filter fun e => (match e with
    | .inl (.inl _) => true
    | .inl (.inr _) => false
    | .inr (_,c) => decide (c ≠ 0)) = true

variable {k : ℕ}

@[simp] theorem fractionalPoint_f (i : Fin (k+1)) :
    fractionalPoint k (f i) = optimalF k i.val := rfl

@[simp] theorem fractionalPoint_g (i : Fin k) :
    fractionalPoint k (g i) = optimalG k i.val := rfl

@[simp] theorem fractionalPoint_tri (T : Triangle k) (c : Fin 3) :
    fractionalPoint k (tri T c) = 1 / 2 := rfl

theorem fractionalPoint_box (k : ℕ) (e : Paid k) :
    0 ≤ fractionalPoint k e ∧ fractionalPoint k e ≤ 1 := by
  rcases e with (i|i) | ⟨T,c⟩
  · exact (optimal_bounds k i.val).1
  · exact (optimal_bounds k i.val).2
  · norm_num [fractionalPoint]

theorem fractionalPoint_triangles (k : ℕ) (T : Triangle k) (c : Fin 3) :
    1 ≤ fractionalPoint k (tri T (c+1)) + fractionalPoint k (tri T (c+2)) := by
  norm_num

theorem xF_fractionalPoint {i : ℕ} (hi : i ≤ k) :
    xF (fractionalPoint k) i = optimalF k i := by
  rw [xF,dite_eq_left (Nat.lt_succ_of_le hi)]
  rfl

@[simp] theorem xG_fractionalPoint (k i : ℕ) :
    xG (fractionalPoint k) i = optimalG k i := by
  rw [xG]
  split
  · rfl
  next hi => exact (ite_eq_right hi).symm

/-- Transfer a row solution through the finite index ranges of the labels. -/
private theorem rows_of_values {x : Paid k → ℝ} {a b : ℕ → ℝ}
    (h : CaterpillarRows k a b) (ha : ∀ i ≤ k, xF x i = a i) (hb : ∀ i, xG x i = b i) :
    CaterpillarRows k (xF x) (xG x) := by
  refine ⟨(hb k).trans h.1,?_,?_⟩
  · rw [ha 0 (Nat.zero_le _),hb]
    exact h.2.1
  · intro i hi
    rw [ha i hi.le,ha (i+1) hi,hb,hb]
    exact h.2.2 i hi

theorem fractionalPoint_rows (k : ℕ) :
    CaterpillarRows k (xF (fractionalPoint k)) (xG (fractionalPoint k)) :=
  rows_of_values (optimal_rows k) (fun _ hi => xF_fractionalPoint hi) (xG_fractionalPoint k)

theorem fractionalPoint_denominator (hk : 2 ≤ k) :
    IsLeast {d : ℕ | CommonDenominator (fractionalPoint k) d} (2 ^ k) :=
  least_common_denominator_paid (by omega) fractionalPoint_f fractionalPoint_g fractionalPoint_tri

@[simp] theorem integralSet_f (i : Fin (k+1)) : f i ∈ integralSet k := by
  simp [integralSet,f]

@[simp] theorem integralSet_g (i : Fin k) : g i ∉ integralSet k := by
  simp [integralSet,g]

@[simp] theorem integralSet_tri (T : Triangle k) (c : Fin 3) :
    tri T c ∈ integralSet k ↔ c ≠ 0 := by
  simp [integralSet,tri]

theorem integralSet_box (k : ℕ) (e : Paid k) :
    0 ≤ indicator (integralSet k) e ∧ indicator (integralSet k) e ≤ 1 := by
  rcases indicator_binary (integralSet k) e with he | he <;> simp [he]

theorem integralSet_triangles (k : ℕ) (T : Triangle k) (c : Fin 3) :
    1 ≤ indicator (integralSet k) (tri T (c+1)) + indicator (integralSet k) (tri T (c+2)) := by
  have hex : ∀ i : Fin 3, i + 1 ≠ 0 ∨ i + 2 ≠ 0 := by decide
  simp only [indicator,integralSet_tri]
  rcases hex c with he | he <;> rw [ite_eq_left he] <;> split <;> norm_num

theorem xF_integralSet {i : ℕ} (hi : i ≤ k) :
    xF (indicator (integralSet k)) i = 1 := by
  simp [xF,Nat.lt_succ_of_le hi,indicator]

@[simp] theorem xG_integralSet (k i : ℕ) : xG (indicator (integralSet k)) i = 0 := by
  unfold xG
  split <;> simp [indicator]

theorem integralSet_rows (k : ℕ) :
    CaterpillarRows k (xF (indicator (integralSet k))) (xG (indicator (integralSet k))) :=
  rows_of_values (integral_attained k).1 (fun _ hi => xF_integralSet hi) (xG_integralSet k)

/-- All k+1 rows of the caterpillar contribute their tight value.
Each of the 3k-2 triangles contributes 3/2. -/
theorem fractionalPoint_sum (hk : 2 ≤ k) :
    ∑ e, fractionalPoint k e = fractionalCost k := by
  have hr : caterpillarCost k (xF (fractionalPoint k)) (xG (fractionalPoint k)) =
      ∑ i ∈ range (k + 1), p i := by
    refine sum_congr rfl fun i hi => ?_
    rw [xF_fractionalPoint (Nat.le_of_lt_succ (mem_range.mp hi)),xG_fractionalPoint,optimal_sum]
  have ht (T : Triangle k) : ∑ c, fractionalPoint k (tri T c) = 3 / 2 := by
    norm_num [Fin.sum_univ_three]
  rw [sum_paid_cost,hr,← fractional_formula (show 1 ≤ k by omega)]
  simp_rw [ht]
  rw [sum_const,card_univ,nsmul_eq_mul,card_triangle hk,mul_comm]

/-- Every f-link is bought and each triangle contributes two edges. -/
theorem integralSet_sum (hk : 2 ≤ k) :
    ∑ e, indicator (integralSet k) e = (integralCost k : ℝ) := by
  have hr : caterpillarCost k (xF (indicator (integralSet k))) (xG (indicator (integralSet k))) =
      (k : ℝ) + 1 := by
    rw [← (integral_attained k).2.2]
    refine sum_congr rfl fun i hi => ?_
    rw [xF_integralSet (Nat.le_of_lt_succ (mem_range.mp hi)),xG_integralSet]
  have ht (T : Triangle k) : ∑ c, indicator (integralSet k) (tri T c) = 2 := by
    norm_num [Fin.sum_univ_three,indicator]
  rw [sum_paid_cost,hr,← integral_formula_real (show 1 ≤ k by omega)]
  simp_rw [ht]
  rw [sum_const,card_univ,nsmul_eq_mul,card_triangle hk,mul_comm]

theorem integralSet_card (hk : 2 ≤ k) :
    (integralSet k).card = integralCost k := by
  have he := integralSet_sum hk
  rw [sum_indicator] at he
  exact_mod_cast he

end MAP.Lower
