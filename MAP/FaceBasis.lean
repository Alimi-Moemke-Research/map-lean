/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CutBasisCore
import MAP.BasicPointDirection
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tight rows and the number of face reductions

If every supported direction preserving the tight cuts vanishes, those
rows span the active coordinates. A linear form separating each step
from all later steps bounds their total number by the ambient dimension.
-/

@[expose] public section
namespace MAP.Face

open Finset MAP.TightRows Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
    [DecidableEq E] {G : Network V F E} {x : E → ℝ} {k : ℕ}

/-- A trivial common kernel on positive active columns gives a laminar basis. -/
theorem basis_of_annihilator (hx : ∀ e, 0 ≤ x e) (hs : Safe G x k)
    (r : V) (A : Finset E) (hp : ∀ e ∈ A, 0 < x e)
    (h : ∀ d : E → ℝ, (∀ e ∉ A, d e = 0) →
      (∀ S : Finset V, Tight G x k S → (∑ e ∈ edgeCut G.paid S, d e) = 0) → d = 0) :
    HasBasis G x k r A := by
  apply basis_of_span hx hs r A hp
  by_contra hn
  obtain ⟨d,hz,ht,_,e,he⟩ :=
    BasicPoint.direction (row G) (rhs G k) (fun _ => 0) x (fun _ => le_rfl) A hn
  have hd : d = 0 := by
    refine h d hz (fun S hS => ?_)
    rw [← row_sum]
    apply ht S
    rw [← family_eq hx,mem_family]
    exact hS
  rw [hd,Pi.zero_apply] at he
  exact lt_irrefl _ he

open Submodule Module

/-- Adding the head of each nonempty suffix strictly increases the span
of the remaining vectors, as witnessed by the corresponding linear form. -/
theorem length_le_finrank {U : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    (w : List U) (h : ∀ l x t, w = l ++ x :: t →
      ∃ φ : U →ₗ[ℝ] ℝ, φ x ≠ 0 ∧ ∀ y ∈ t, φ y = 0) :
    w.length ≤ finrank ℝ (span ℝ {y | y ∈ w}) := by
  induction w with
  | nil => exact Nat.zero_le _
  | cons x t ih =>
    obtain ⟨φ,hx,ht⟩ := h [] x t rfl
    have hker : span ℝ {y | y ∈ t} ≤ LinearMap.ker φ :=
      span_le.mpr fun y hy => LinearMap.mem_ker.mpr (ht y hy)
    have hlt : span ℝ {y | y ∈ t} < span ℝ {y | y ∈ x :: t} := by
      refine ⟨span_mono (fun _ hy => List.mem_cons_of_mem _ hy),fun hl => hx ?_⟩
      exact LinearMap.mem_ker.mp (hker (hl (subset_span (show x ∈ x :: t from List.mem_cons_self))))
    have htail := ih (fun l z s he => h (x :: l) z s (congrArg (x :: ·) he))
    exact Nat.succ_le_of_lt (htail.trans_lt (finrank_lt_finrank_of_lt hlt))

omit [DecidableEq E] in
theorem length_le_card (w : List (E → ℝ)) (h : ∀ l x t, w = l ++ x :: t →
    ∃ φ : (E → ℝ) →ₗ[ℝ] ℝ, φ x ≠ 0 ∧ ∀ y ∈ t, φ y = 0) :
    w.length ≤ Fintype.card E := by
  have hb := (length_le_finrank w h).trans (finrank_mono le_top)
  rwa [finrank_top,Module.finrank_fintype_fun_eq_card] at hb

end MAP.Face
