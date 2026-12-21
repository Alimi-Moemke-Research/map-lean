/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Ring.Abs

/-! # Bounds for the sum of absolute integer coordinates -/

@[expose] public section
namespace MAP.Backend.Face

open Finset

theorem norm_eq {v : Vec} {n : ℕ} (h : v.length = n) :
    norm v = ∑ i : Fin n, (v.getD i.val 0).natAbs := by
  subst n
  rw [norm,← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [List.getD]

theorem norm_cast {v : Vec} {n : ℕ} (h : v.length = n) :
    (norm v : ℤ) = ∑ i : Fin n, |v.getD i.val 0| := by
  rw [norm_eq h,Nat.cast_sum]
  simp only [Int.natCast_natAbs]

/-- Every coordinate, including a zero padding entry, is bounded by the norm. -/
theorem abs_get (v : Vec) (i : ℕ) : |v.getD i 0| ≤ (norm v : ℤ) := by
  by_cases hi : i < v.length
  · rw [norm_cast (v := v) rfl]
    exact single_le_sum (f := fun j : Fin v.length => |v.getD j.val 0|)
      (fun _ _ => abs_nonneg _) (mem_univ ⟨i,hi⟩)
  · simp [List.getD,hi]

/-- A row of coefficients in {-1, 0, 1} has slope bounded by the
sum of the absolute direction coordinates. -/
theorem dot_abs {n : ℕ} {u v : Vec} (hu : Small n u) (hv : v.length = n) :
    |dot u v| ≤ (norm v : ℤ) := by
  rw [dot_eq hu.1,norm_cast hv]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hi : i.val < u.length := hu.1.symm ▸ i.isLt
  have hm : u.getD i.val 0 ∈ u := by
    simp [List.getD,hi]
  rcases hu.2 _ hm with h | h | h <;> rw [h] <;> simp

theorem norm_neg (v : Vec) : norm (v.map Neg.neg) = norm v := by
  simp [norm,Function.comp_def]

/-- Clearing denominators and adding a direction grows the norm by at
most the corresponding nonnegative linear combination. -/
theorem norm_combine (x d : Vec) (b c : ℤ) (h : x.length = d.length) :
    norm (combine x d b c) ≤ b.natAbs * norm x + c.natAbs * norm d := by
  rw [norm_eq (combine_length x d b c),norm_eq (v := x) rfl,norm_eq h.symm,
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [combine_get i.isLt,← Int.natAbs_mul,← Int.natAbs_mul]
  exact Int.natAbs_add_le _ _

end MAP.Backend.Face
