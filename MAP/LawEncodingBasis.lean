/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CompressLaw
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A nonsingular subsystem of the marginal equations

Keep only positive coordinates and choose a basis among the restricted
rows. This produces a square system without changing any right-hand side.
-/

@[expose] public section
namespace MAP.Weighted

open Finset MAP.BasicPoint Submodule

theorem square_subsystem {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (M : R → I → ℝ) (hs : span ℝ (Set.range M) = ⊤) :
    ∃ f : I ↪ R, (Matrix.of (fun i => M (f i))).det ≠ 0 := by
  classical
  obtain ⟨K,g,hg,hspan,hli⟩ := exists_linearIndependent' ℝ M
  let _ : Fintype K := Fintype.ofInjective g hg
  have hc := finrank_span_eq_card hli
  rw [hspan,hs,finrank_top,Module.finrank_fintype_fun_eq_card] at hc
  let e := Fintype.equivOfCardEq hc
  let f : I ↪ R := ⟨g ∘ e,hg.comp e.injective⟩
  let A : Matrix I I ℝ := Matrix.of (fun i => M (f i))
  have hrow : LinearIndependent ℝ A.row := hli.comp e e.injective
  exact ⟨f,((A.isUnit_iff_isUnit_det).mp (Matrix.linearIndependent_row_iff_isUnit.mp hrow)).ne_zero⟩

/-- On the positive coordinates of a basic representation the chosen
equations form an invertible zero-one matrix. Scaling the right sides
by d gives integers when the original equations have denominator d. -/
theorem square_binary {I R : Type} [Fintype I] [Fintype R] [DecidableEq I]
    (M : R → I → ℝ) (hm : ∀ r i, M r i = 0 ∨ M r i = 1)
    (y : I → ℝ) (hy : ∀ i, 0 ≤ y i)
    (hs : span ℝ (Set.range (fun r => restricted y (M r))) = ⊤)
    (d : ℕ) (hb : ∀ r, ∃ b : ℤ, (d : ℝ) * (∑ i, M r i * y i) = b) :
    ∃ A : Matrix ↥(support y) ↥(support y) ℝ, A.det ≠ 0 ∧
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i, ∃ b : ℤ, (∑ j, A i j * ((d : ℝ) * y j.val)) = b) := by
  classical
  obtain ⟨f,hf⟩ := square_subsystem _ hs
  refine ⟨_,hf,fun i j => hm (f i) j.val,?_⟩
  intro i
  obtain ⟨b,hb⟩ := hb (f i)
  refine ⟨b,?_⟩
  simp only [Matrix.of_apply,restricted]
  rw [← hb,mul_sum,sum_coe_sort (support y) (fun j => M (f i) j * ((d : ℝ) * y j))]
  trans ∑ j ∈ support y, (d : ℝ) * (M (f i) j * y j)
  · exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · apply sum_subset (subset_univ _)
    intro j _ hj
    have hz := le_antisymm (le_of_not_gt (fun h => hj (mem_support.mpr h))) (hy j)
    simp [hz]

end MAP.Weighted
