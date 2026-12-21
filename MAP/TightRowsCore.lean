/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Tight rows of a labelled cut system

The fixed labels each supply one unit of capacity. The paid variables
are indexed by labels, even for parallel edges. A fixed vertex orients
each cut by selecting its shore that avoids this vertex.
-/

@[expose] public section
noncomputable section
namespace MAP.TightRows

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
    (G : Network V F E) (x : E → ℝ) (k : ℕ)

def capacity (S : Finset V) : ℝ :=
  ((edgeCut G.free S).card : ℝ) + ∑ e ∈ edgeCut G.paid S, x e

def Safe : Prop :=
  ∀ S : Finset V, IsNonTrivialCut S → (k : ℝ) ≤ capacity G x S

def Tight (S : Finset V) : Prop :=
  IsNonTrivialCut S ∧ capacity G x S = k

def family : Finset (Finset V) := by
  classical
  exact univ.filter (Tight G x k)

def oriented (r : V) : Finset (Finset V) :=
  (family G x k).filter (fun S => r ∉ S)

@[simp] theorem mem_family {S : Finset V} :
    S ∈ family G x k ↔ Tight G x k S := by
  classical
  simp [family]

@[simp] theorem mem_oriented {r : V} {S : Finset V} :
    S ∈ oriented G x k r ↔ Tight G x k S ∧ r ∉ S := by
  simp [oriented]

@[simp] theorem capacity_compl (S : Finset V) : capacity G x Sᶜ = capacity G x S := by
  simp only [capacity,edgeCut_compl]

theorem Tight.compl {G : Network V F E} {x : E → ℝ} {k : ℕ} {S : Finset V}
    (h : Tight G x k S) : Tight G x k Sᶜ :=
  ⟨isNonTrivialCut_compl h.1,(capacity_compl G x S).trans h.2⟩

variable [DecidableEq E]

def row (S : Finset V) (e : E) : ℝ := if e ∈ edgeCut G.paid S then 1 else 0

omit [Fintype F] in
@[simp] theorem row_compl (S : Finset V) : row G Sᶜ = row G S := by
  funext e
  simp only [row,edgeCut_compl]

theorem oriented_image (r : V) :
    row G '' (↑(oriented G x k r) : Set (Finset V)) =
      row G '' (↑(family G x k) : Set (Finset V)) := by
  ext y
  constructor
  · rintro ⟨S,hS,rfl⟩
    exact ⟨S,filter_subset _ _ hS,rfl⟩
  · rintro ⟨S,hS,rfl⟩
    have ht := (mem_family G x k).mp hS
    by_cases hr : r ∈ S
    · exact ⟨Sᶜ,(mem_oriented G x k).mpr ⟨ht.compl,fun h => mem_compl.mp h hr⟩,row_compl G S⟩
    · exact ⟨S,(mem_oriented G x k).mpr ⟨ht,hr⟩,rfl⟩

omit [Fintype F] in
theorem row_sum (S : Finset V) :
    (∑ e, row G S e * x e) = ∑ e ∈ edgeCut G.paid S, x e := by
  simp only [row,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem capacity_eq (S : Finset V) :
    capacity G x S = ((edgeCut G.free S).card : ℝ) + ∑ e, row G S e * x e := by
  rw [row_sum]
  rfl

end MAP.TightRows
end
