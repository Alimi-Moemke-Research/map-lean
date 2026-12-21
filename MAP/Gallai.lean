/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Induced

/-!
# Gallai–Edmonds components on the original vertex type

The reassembly step combines matchings on disjoint parts of one graph.
We therefore keep every component matching on the original vertex type,
specifying the component by its covered set. The singleton-component
lemmas allow an isolated vertex to stand for a deleted vertex.
-/

@[expose] public section
namespace MAP.Gallai

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
theorem biUnion_components (S : Finset V) :
    (inducedCompFinsets G S).biUnion id = S := by
  ext v
  constructor
  · intro hv
    obtain ⟨K,hK,hvK⟩ := mem_biUnion.mp hv
    exact (mem_inducedCompFinsets_props G S hK).subset hvK
  · intro hv
    exact mem_biUnion.mpr ⟨_, mem_image.mpr ⟨v,hv,rfl⟩,
      subset_iterInducedNbh G S S.card {v} (mem_singleton_self v)⟩

omit [Fintype V] in
theorem pairwise_components (S : Finset V) :
    (↑(inducedCompFinsets G S) : Set (Finset V)).PairwiseDisjoint id :=
  fun K hK L hL hne => inducedCompFinsets_pairwiseDisjoint G S K hK L hL hne

variable {K : Finset V} {u v : V}

/-- Every exit from a component of exposed vertices ends at the separator. -/
theorem exits (hK : K ∈ inducedCompFinsets G (gallaiD G))
    (hu : u ∈ K) (hv : v ∉ K) (hadj : G.Adj u v) : v ∈ gallaiA G := by
  have p := mem_inducedCompFinsets_props G _ hK
  have hn : v ∉ gallaiD G := fun h => hv (p.closed _ hu _ h hadj)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,u,p.subset hu,hadj.symm⟩

theorem odd_component (hK : K ∈ inducedCompFinsets G (gallaiD G)) : Odd K.card :=
  ((edmonds_gallai_decomposition G).2.1 K hK).2

/-- Deleting a prescribed vertex allows the remainder of its component
to be matched internally. -/
theorem delete_in_component (hK : K ∈ inducedCompFinsets G (gallaiD G)) (hv : v ∈ K) :
    ∃ M, IsEdgeMatching G M ∧ matchedFinset M = K.erase v := by
  have fc := ((edmonds_gallai_decomposition G).2.1 K hK).1
  exact ((Matching.factorCritical_induce_iff G K).mp fc).2 v hv

/-- Restrict a maximum matching to the residual class. -/
theorem perfect_C : ∃ M, IsEdgeMatching G M ∧ matchedFinset M = gallaiC G := by
  obtain ⟨M,hM⟩ := exists_isMaxEdgeMatching G
  have hC := ((edmonds_gallai_decomposition G).2.2.1 M hM).1
  let N := M.filter fun e => ∀ x ∈ e, x ∈ gallaiC G
  refine ⟨N,edgeMatching_subset hM.1 (filter_subset _ _),?_⟩
  ext v
  constructor
  · intro hv
    obtain ⟨_,e,he,hve⟩ := mem_filter.mp hv
    exact (mem_filter.mp he).2 v hve
  · intro hv
    obtain ⟨w,hw,hvw⟩ := hC v hv
    refine mem_filter.mpr ⟨mem_univ _,s(v,w),mem_filter.mpr ⟨hvw,?_⟩,Sym2.mem_mk_left ..⟩
    intro x hx
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hv
    · exact hw

theorem isolated_in_D (hi : ∀ w, ¬ G.Adj v w) : v ∈ gallaiD G := by
  obtain ⟨M,hM⟩ := exists_isMaxEdgeMatching G
  refine (mem_gallaiD_iff G v).mpr ⟨M,hM,?_⟩
  intro hv
  obtain ⟨_,e,he,hve⟩ := mem_filter.mp hv
  obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact hi w (G.mem_edgeFinset.mp (hM.1.1 he))

theorem component_of_isolated (hi : ∀ w, ¬ G.Adj v w) :
    {v} ∈ inducedCompFinsets G (gallaiD G) := by
  have single (n : ℕ) : iterInducedNbh G (gallaiD G) n {v} = {v} := by
    induction n with
    | zero => rfl
    | succ n ih => simpa [iterInducedNbh,hi] using ih
  exact mem_image.mpr ⟨v,isolated_in_D G hi,single _⟩

end MAP.Gallai
