/- SPDX-License-Identifier: Apache-2.0 -/
module

public import KernelCore
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.List.GetD

/-!
# Correctness of the integral kernel direction

If the rational kernel vanishes, any real solution of the homogeneous
equations vanishes after composition with each rational linear functional
on the reals. Such functionals separate points. In the other case, clearing
denominators preserves a nonzero coordinate and the homogeneous equations.
-/

@[expose] public section
namespace MAP.Backend.Face

open Cslib.LinearAlgebra

private theorem basis_spec (M : RatTable) :
    LinearIndependent ℚ (fun i : Fin (ratKernelBasis M).length =>
      fun j : Fin M.numCols => ((ratKernelBasis M).get i).getD j.val 0) ∧
    Submodule.span ℚ (Set.range fun i : Fin (ratKernelBasis M).length =>
      fun j : Fin M.numCols => ((ratKernelBasis M).get i).getD j.val 0) =
      LinearMap.ker M.toMatrix.mulVecLin := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hli,hsp⟩ := rationalElim_spec M
  exact ⟨hli,hsp⟩

private theorem basis_length {M : RatTable} {v : List ℚ} (hv : v ∈ ratKernelBasis M) :
    v.length = M.numCols := by
  simp only [ratKernelBasis,rationalElim,List.mem_map] at hv
  obtain ⟨j,_,rfl⟩ := hv
  rw [buildKernelVec,List.length_map,List.length_range]
  exact (bareissElim_inv (clearDenoms_wellFormed M)).dims.2

private theorem basis_nil {M : RatTable} (h : ratKernelBasis M = []) :
    LinearMap.ker M.toMatrix.mulVecLin = ⊥ := by
  have hs := (basis_spec M).2
  rw [← hs,h]
  simp

private theorem basis_cons {M : RatTable} {v : List ℚ} {vs : List (List ℚ)}
    (h : ratKernelBasis M = v :: vs) :
    (fun j : Fin M.numCols => v.getD j.val 0) ≠ 0 ∧
    (fun j : Fin M.numCols => v.getD j.val 0) ∈ LinearMap.ker M.toMatrix.mulVecLin := by
  obtain ⟨hi,hs⟩ := basis_spec M
  rw [h] at hi hs
  refine ⟨?_,?_⟩
  · exact hi.ne_zero (⟨0,by simp⟩ : Fin (v :: vs).length)
  rw [← hs]
  exact Submodule.subset_span ⟨⟨0,by simp⟩,rfl⟩

variable {n : ℕ} {rs : List (List ℤ)}

private theorem kernel_iff (hr : ∀ r ∈ rs, r.length = n) (y : Fin n → ℚ) :
    y ∈ LinearMap.ker (kernelTable n rs).toMatrix.mulVecLin ↔
      ∀ r ∈ rs, ∑ i : Fin n, (r.getD i.val 0 : ℚ) * y i = 0 := by
  have he (k : Fin rs.length) (i : Fin n) :
      (kernelTable n rs).toMatrix k i = (rs[k.val].getD i.val 0 : ℚ) := by
    have hi : i.val < rs[k.val].length := by rw [hr _ (List.getElem_mem _)]; exact i.isLt
    simp only [Cslib.RowTable.toMatrix_apply,Cslib.RowTable.entry,kernelTable]
    rw [List.getD_eq_getElem _ _ (n := k.val) (by simp),List.getElem_map,
      List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getD_eq_getElem _ _ hi]
  unfold kernelTable
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply,funext_iff]
  change (∀ k : Fin rs.length,
    ∑ i : Fin n, (kernelTable n rs).toMatrix k i * y i = 0) ↔ _
  simp_rw [he]
  constructor
  · intro h r hr'
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hr'
    exact h ⟨k,hk⟩
  · exact fun h k => h _ (List.getElem_mem _)

private theorem vanishes (hr : ∀ r ∈ rs, r.length = n)
    (h : ratKernelBasis (kernelTable n rs) = [])
    (y : Fin n → ℝ) (hy : ∀ r ∈ rs, ∑ i : Fin n, (r.getD i.val 0 : ℝ) * y i = 0) :
    y = 0 := by
  funext i
  apply (Module.forall_dual_apply_eq_zero_iff ℚ (y i)).mp
  intro φ
  have hm : (fun j => φ (y j)) ∈ LinearMap.ker (kernelTable n rs).toMatrix.mulVecLin := by
    apply (kernel_iff hr _).mpr
    intro r hmem
    have hh := congrArg φ (hy r hmem)
    simp only [← zsmul_eq_mul,map_sum,map_zsmul,map_zero] at hh
    simpa only [zsmul_eq_mul] using hh
  erw [basis_nil h,Submodule.mem_bot] at hm
  exact congrFun hm i

private theorem clearRow_entry {v : List ℚ} (hv : v.length = n) (i : Fin n) :
    ((clearRow v).getD i.val 0 : ℚ) = (rowDenomProd v : ℚ) * v.getD i.val 0 := by
  have hi : i.val < v.length := hv.symm ▸ i.isLt
  simp only [clearRow]
  rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getD_eq_getElem _ _ hi]
  exact cast_clearRow_mem (List.getElem_mem hi)

private theorem clearRow_nonzero {v : List ℚ} (hv : v.length = n)
    (hne : (fun i : Fin n => v.getD i.val 0) ≠ 0) :
    ∃ i : Fin n, (clearRow v).getD i.val 0 ≠ 0 := by
  by_contra! h
  apply hne
  funext i
  have he := (clearRow_entry hv i).symm
  rw [h,Int.cast_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr (rowDenomProd_pos v).ne')

private theorem clearRow_dot {v : List ℚ} (hv : v.length = n) {r : List ℤ}
    (h : ∑ i : Fin n, (r.getD i.val 0 : ℚ) * v.getD i.val 0 = 0) :
    ∑ i : Fin n, r.getD i.val 0 * (clearRow v).getD i.val 0 = 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum,Int.cast_zero,← mul_zero (rowDenomProd v : ℚ),← h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul,clearRow_entry hv i,mul_left_comm]

/-- Either the real kernel is trivial and the procedure reports the empty
list, or it returns a nonzero integral direction orthogonal to every row. -/
theorem kernelVec_spec (n : ℕ) (rs : List (List ℤ)) (hr : ∀ r ∈ rs, r.length = n) :
    ((∀ y : Fin n → ℝ, (∀ r ∈ rs, ∑ i : Fin n, (r.getD i.val 0 : ℝ) * y i = 0) →
      y = 0) ∧ kernelVec n rs = []) ∨
    ((kernelVec n rs).length = n ∧ (∃ i : Fin n, (kernelVec n rs).getD i.val 0 ≠ 0) ∧
      ∀ r ∈ rs, ∑ i : Fin n, r.getD i.val 0 * (kernelVec n rs).getD i.val 0 = 0) := by
  unfold kernelVec
  cases h : ratKernelBasis (kernelTable n rs) with
  | nil => exact .inl ⟨vanishes hr h,rfl⟩
  | cons v vs =>
    have hv : v.length = n := basis_length (M := kernelTable n rs) (by rw [h]; simp)
    obtain ⟨hne,hmem⟩ := basis_cons h
    refine .inr ⟨?_,clearRow_nonzero hv hne,fun r hrow => ?_⟩
    · simpa only [List.headD_cons,clearRow,List.length_map] using hv
    · exact clearRow_dot hv ((kernel_iff hr _).mp hmem r hrow)

end MAP.Backend.Face
