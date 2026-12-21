/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Common denominators for finite laws

A square zero-one matrix has determinant of absolute value at most
the factorial of its order. If the determinant is nonzero and the
right-hand side is integral, the adjugate supplies a single denominator
for every coordinate of the nonnegative solution.
-/

@[expose] public section
namespace MAP.Weighted

open Finset Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

theorem det_bound (M : Matrix I I ℝ) (hM : ∀ i j, M i j = 0 ∨ M i j = 1) :
    |M.det| ≤ ((Fintype.card I).factorial : ℝ) := by
  rw [Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm I, (1 : ℝ) := by
      refine sum_le_sum ?_
      intro σ _
      by_cases h : ∀ i, M (σ i) i = 1
      · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;> simp [h,hs]
      push Not at h
      obtain ⟨i,hi⟩ := h
      rw [prod_eq_zero (f := fun i => M (σ i) i) (mem_univ i) ((hM (σ i) i).resolve_right hi)]
      simp
    _ = _ := by simp [Fintype.card_perm]

private theorem cast_magnitude (k : ℤ) : (k.natAbs : ℝ) = |(k : ℝ)| := by
  rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

/-- A common positive denominator for a nonnegative vector determined
by an invertible zero-one matrix and integral row totals. -/
theorem law_denominator (M : Matrix I I ℝ) (hdet : M.det ≠ 0)
    (hM : ∀ i j, M i j = 0 ∨ M i j = 1) (y : I → ℝ)
    (hy : ∀ j, 0 ≤ y j) (hb : ∀ i, ∃ b : ℤ, ∑ j, M i j * y j = b) :
    ∃ D : ℕ, 0 < D ∧ D ≤ (Fintype.card I).factorial ∧
      ∀ j, ∃ n : ℕ, (D : ℝ) * y j = n := by
  let A : Matrix I I ℤ := Matrix.of (fun i j => if M i j = 0 then 0 else 1)
  have he : (Int.castRingHom ℝ).mapMatrix A = M := by
    ext i j
    rcases hM i j with h|h <;> simp [RingHom.mapMatrix_apply,A,h]
  have hd : (A.det : ℝ) = M.det := by
    change Int.castRingHom ℝ A.det = _
    rw [RingHom.map_det,he]
  have hD : (A.det.natAbs : ℝ) = |M.det| := by rw [cast_magnitude,hd]
  refine ⟨A.det.natAbs,?_,?_,?_⟩
  · exact_mod_cast (show (0 : ℝ) < A.det.natAbs by rw [hD]; exact abs_pos.mpr hdet)
  · exact_mod_cast (hD.le.trans (det_bound M hM))
  choose b h using hb
  have ha : (Int.castRingHom ℝ).mapMatrix A.adjugate = M.adjugate := by
    rw [RingHom.map_adjugate,he]
  have hyb : M *ᵥ y = fun i => (b i : ℝ) := funext h
  have heq : M.adjugate *ᵥ (fun i => (b i : ℝ)) = M.det • y := by
    rw [← hyb,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  intro j
  have hnum : ((A.adjugate *ᵥ b) j : ℝ) = M.det * y j := by
    refine Eq.trans ?_ (congrFun heq j)
    rw [← ha]
    change ((∑ i, A.adjugate j i * b i : ℤ) : ℝ) = ∑ i, (A.adjugate j i : ℝ) * b i
    rw [Int.cast_sum]
    exact sum_congr rfl fun _ _ => Int.cast_mul _ _
  refine ⟨((A.adjugate *ᵥ b) j).natAbs,?_⟩
  rw [hD,cast_magnitude,hnum,abs_mul,abs_of_nonneg (hy j)]

end MAP.Weighted
