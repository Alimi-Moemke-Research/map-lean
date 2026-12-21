/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BasicPointCore
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A direction annihilating the tight rows

A linear form vanishing on a proper row span gives a perturbation
supported on the free coordinates. Orient the perturbation to avoid
increasing the objective. For nonnegative costs we can also require
that some coordinate decreases, even if some costs are zero.
-/

@[expose] public section
namespace MAP.BasicPoint

open Finset

variable {E I : Type*} [Fintype E] [Fintype I]

omit [Fintype I] in
/-- Lift a nonzero annihilating linear form to the ambient coordinates
by evaluating it on the restricted unit vectors. -/
private theorem kernel_vector (row : I → E → ℝ) (T : Finset I) (S : Finset E)
    (h : Submodule.span ℝ ((fun i (e : ↥S) => row i e.val) '' (T : Set I)) ≠ ⊤) :
    ∃ d : E → ℝ, d ≠ 0 ∧ (∀ e ∉ S, d e = 0) ∧ ∀ i ∈ T, (∑ e, row i e * d e) = 0 := by
  classical
  let L := Submodule.span ℝ ((fun i (e : ↥S) => row i e.val) '' (T : Set I))
  obtain ⟨φ,hφ,hL⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (show L < ⊤ from h.lt_top) inferInstance
  let unit (e : E) (j : ↥S) : ℝ := if e = j.val then 1 else 0
  let d (e : E) := φ (unit e)
  have dot (f : E → ℝ) : (∑ e, f e * d e) = φ (fun i : ↥S => f i.val) := by
    have hex : (∑ e, f e • unit e) = fun i : ↥S => f i.val := by
      ext i
      simp [unit]
    rw [← hex,map_sum]
    simp [d]
  refine ⟨d,?_,?_,?_⟩
  · intro hn
    apply hφ
    apply LinearMap.ext
    intro y
    let f : E → ℝ := fun e => if he : e ∈ S then y ⟨e,he⟩ else 0
    have he : (fun i : ↥S => f i.val) = y := by ext i; simp [f]
    have hz := dot f
    rw [he,hn] at hz
    simpa using hz.symm
  · intro e he
    have hz : unit e = 0 := by
      ext i
      have hne : e ≠ i.val := fun h => he (h.symm ▸ i.property)
      simp [unit,hne]
    simp [d,hz]
  · intro i hi
    rw [dot,← Submodule.mem_bot ℝ,← hL]
    exact Submodule.mem_map.mpr ⟨_,Submodule.subset_span ⟨i,hi,rfl⟩,rfl⟩

private theorem orient (c d : E → ℝ) (hc : ∀ e, 0 ≤ c e) (hd : d ≠ 0) :
    ∃ z : E → ℝ, (z = d ∨ z = -d) ∧ (∑ e, c e * z e) ≤ 0 ∧ ∃ e, z e < 0 := by
  by_cases h : (∑ e, c e * d e) ≤ 0 ∧ ∃ e, d e < 0
  · exact ⟨d,.inl rfl,h⟩
  refine ⟨-d,.inr rfl,?_,?_⟩
  · have hn : 0 ≤ ∑ e, c e * d e := by
      by_contra! hlt
      have hpos : ∀ e, 0 ≤ d e := fun e => le_of_not_gt fun he => h ⟨hlt.le,e,he⟩
      exact hlt.not_ge (sum_nonneg fun e _ => mul_nonneg (hc e) (hpos e))
    simpa [sum_neg_distrib] using hn
  · by_contra! hn
    have hneg (e : E) : d e ≤ 0 := by simpa using hn e
    have hs : (∑ e, c e * d e) ≤ 0 :=
      sum_nonpos fun e _ => mul_nonpos_of_nonneg_of_nonpos (hc e) (hneg e)
    exact hd (funext fun e => le_antisymm (hneg e) (le_of_not_gt fun he => h ⟨hs,e,he⟩))

theorem direction (row : I → E → ℝ) (b : I → ℝ) (c x : E → ℝ)
    (hc : ∀ e, 0 ≤ c e) (S : Finset E)
    (h : Submodule.span ℝ
      ((fun i (e : ↥S) => row i e.val) '' (↑(tight row b x) : Set I)) ≠ ⊤) :
    ∃ d : E → ℝ, (∀ e ∉ S, d e = 0) ∧ (∀ i ∈ tight row b x, (∑ e, row i e * d e) = 0) ∧
      (∑ e, c e * d e) ≤ 0 ∧ ∃ e, d e < 0 := by
  obtain ⟨d,hd,hz,ht⟩ := kernel_vector row _ S h
  obtain ⟨z,hz',hcost,hneg⟩ := orient c d hc hd
  refine ⟨z,?_,?_,hcost,hneg⟩
  · intro e he
    rcases hz' with rfl | rfl
    · exact hz e he
    · simp [hz e he]
  · intro i hi
    rcases hz' with rfl | rfl
    · exact ht i hi
    · simp [sum_neg_distrib,ht i hi]

end MAP.BasicPoint
