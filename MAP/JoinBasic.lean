/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.JoinDominantCore
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sum

/-!
# Reduction to basic points of the odd-cut polytope
-/

@[expose] public section
noncomputable section
namespace MAP.Join

open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : E → Sym2 V) (T : Finset V)

theorem mix (y z : E → ℝ) (hy : HasLaw G T y) (hz : HasLaw G T z)
    (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (huv : u + v = 1) :
    HasLaw G T (fun e => u * y e + v * z e) := by
  obtain ⟨I,s,μ,L,h⟩ := hy
  obtain ⟨J,t,ν,R,k⟩ := hz
  refine ⟨I ⊕ J,s.disjSum t,Sum.elim (fun i => u * μ i) (fun j => v * ν j),Sum.elim L R,
    ⟨?_,?_,?_,?_⟩⟩
  · rintro (i|j) hi
    · exact mul_pos hu (h.pos i (inl_mem_disjSum.mp hi))
    · exact mul_pos hv (k.pos j (inr_mem_disjSum.mp hi))
  · rw [sum_disjSum]
    simp only [Sum.elim_inl,Sum.elim_inr,← mul_sum,h.total,k.total,mul_one,huv]
  · rintro (i|j) hi
    · exact h.feasible i (inl_mem_disjSum.mp hi)
    · exact k.feasible j (inr_mem_disjSum.mp hi)
  · intro e
    rw [sum_disjSum,← h.marginal,← k.marginal,mul_sum,mul_sum]
    simp only [Sum.elim_inl,Sum.elim_inr,mul_ite_zero]
    rfl

theorem lift_basic (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hs : Safe G T x)
    (hb : ∀ y, (∀ e, 0 ≤ y e ∧ y e ≤ 1) → Safe G T y →
      BasicPoint.BoxSpans (row G) (rhs T) y → HasLaw G T y) :
    HasLaw G T x :=
  BasicPoint.box_induction (row G) (rhs T) (HasLaw G T) (mix G T)
    (fun y hy hf => hb y hy ((safe_iff G T y (fun e => (hy e).1)).mpr hf)) x hx
    ((safe_iff G T x (fun e => (hx e).1)).mp hs)

end MAP.Join
