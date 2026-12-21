/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.HeavyBoundary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Choosing a separator and an exit in Appendix B -/

@[expose] public section
noncomputable section
namespace MAP.Endpoint

open Finset MAP.Separator MAP.Matching MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (A : Finset G.Block) (hm : G.FreeMatching)
    (o : Orientation G) (x : E → ℝ)

/-- The selected flag is the genuine free label paired to an endpoint
inside the same component whose cut pays for the purchase. -/
theorem separator_choice (ha : A.Nonempty) (hf : G.Feasible univ)
    (hn : ¬ IsFactorCritical (graph G A hm o ∅)) :
    ∃ D B, ChargeSet (graph G A hm o ∅) (matching G A) none D B ∧
    ∃ K ∈ confined D (neighborhood (graph G A hm o ∅)) B, ∃ b ∈ B, ∃ u ∈ K,
      s(b,u) ∈ matching G A ∧ ∃ j : F, tag G A b = some (.inl j) ∧
      gallaiD (graph G A hm o ∅) ∪ B ⊆ gallaiD (graph G A hm o {j}) := by
  have hM := matching_ok G A hm o ∅
  have hone := matching_card G A
  have hr := matching_misses_root G A
  obtain ⟨D,B,hch⟩ := charge_set_exists (connected G A hm o ∅ ha hf) hn hM hone hr
  obtain ⟨b,hb,u,z,hbu,hbz,_,_,hout,hnew⟩ := choose_exposure hM hone hr
    hch.components hch.avoids hch.separator hch.minimal
  obtain ⟨f,hf'⟩ := hch.assignment
  let K := (f ⟨b,hb⟩).val
  have hK := (f ⟨b,hb⟩).property
  obtain ⟨v,hv,he⟩ := hf' ⟨b,hb⟩
  have hu : u ∈ K := (edgeMatching_eq_of_mk_mem hM hbu he).symm ▸ hv
  have huz : u ≠ z := fun h => hout (mem_biUnion.mpr ⟨K,hK,h ▸ hu⟩)
  have hg := separator_inflexible G A hm o (hch.separator hb)
  obtain ⟨j,hj⟩ : ∃ j : F, tag G A b = some (.inl j) := by
    rcases ht : tag G A b with _ | (j|v)
    · rw [ht] at hg; exact (hg trivial).elim
    · exact ⟨j,rfl⟩
    · rw [ht] at hg; exact (hg trivial).elim
  have hle := monotone G A hm o (empty_subset ({j} : Finset F))
  have hflex : flexible G {j} (tag G A b) := by rw [hj]; exact mem_singleton_self j
  have hadj := shift G A hm o {j} (matching_tag G A hbu) hflex (hle hbz) huz
  exact ⟨D,B,hch,K,hK,b,hb,u,hu,hbu,j,hj,
    union_subset (gallaiD_mono_near hle hM hone) (hnew _ hle hadj)⟩

end MAP.Endpoint
