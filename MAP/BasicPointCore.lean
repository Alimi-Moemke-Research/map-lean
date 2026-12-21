/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tight rows on the free coordinates of a finite linear program

In the nonnegative orthant the free coordinates are the positive ones.
In a unit box they are the strictly fractional ones.
-/

@[expose] public section
namespace MAP.BasicPoint

open Finset

variable {E I : Type*} [Fintype E] [Fintype I]

noncomputable def support (x : E → ℝ) : Finset E := univ.filter fun e => 0 < x e

noncomputable def fractional (x : E → ℝ) : Finset E :=
  univ.filter fun e => 0 < x e ∧ x e < 1

noncomputable def tight (row : I → E → ℝ) (b : I → ℝ) (x : E → ℝ) : Finset I :=
  univ.filter fun i => ∑ e, row i e * x e = b i

def restricted (x : E → ℝ) (f : E → ℝ) : ↥(support x) → ℝ := fun e => f e.val

def restrictedFrac (x : E → ℝ) (f : E → ℝ) : ↥(fractional x) → ℝ := fun e => f e.val

def Spans (row : I → E → ℝ) (b : I → ℝ) (x : E → ℝ) : Prop :=
  Submodule.span ℝ ((fun i => restricted x (row i)) '' (↑(tight row b x) : Set I)) = ⊤

def BoxSpans (row : I → E → ℝ) (b : I → ℝ) (x : E → ℝ) : Prop :=
  Submodule.span ℝ ((fun i => restrictedFrac x (row i)) '' (↑(tight row b x) : Set I)) = ⊤

@[simp] theorem mem_support {x : E → ℝ} {e : E} : e ∈ support x ↔ 0 < x e := by
  simp [support]

@[simp] theorem mem_fractional {x : E → ℝ} {e : E} :
    e ∈ fractional x ↔ 0 < x e ∧ x e < 1 := by simp [fractional]

@[simp] theorem mem_tight {row : I → E → ℝ} {b : I → ℝ} {x : E → ℝ} {i : I} :
    i ∈ tight row b x ↔ ∑ e, row i e * x e = b i := by simp [tight]

end MAP.BasicPoint
