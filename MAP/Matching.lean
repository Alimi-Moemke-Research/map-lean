/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.MatchingCore

/-!
# Two representations of an auxiliary matching

The polynomial solver uses Mathlib subgraphs. The Gallai–Edmonds library
uses finite sets of edges. Only auxiliary simple graphs pass through this
interface. Original MAP labels are kept in a separate table.
-/

@[expose] public section
namespace MAP.Matching
open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.ForMathlib.SimpleGraph.Subgraph (IsMaximumMatching)

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

/-- View the edges of a subgraph as a finite set for matching theory. -/
noncomputable def edges (M : G.Subgraph) : Finset (Sym2 V) :=
  (Set.toFinite M.edgeSet).toFinset

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_edges {M : G.Subgraph} {e : Sym2 V} :
    e ∈ edges M ↔ e ∈ M.edgeSet := Set.Finite.mem_toFinset _

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem card_edges (M : G.Subgraph) : (edges M).card = M.edgeSet.ncard :=
  (Set.ncard_eq_toFinset_card M.edgeSet (Set.toFinite _)).symm

omit [DecidableEq V] in
theorem as_edge_matching {M : G.Subgraph} (hM : M.IsMatching) :
    IsEdgeMatching G (edges M) := by
  refine ⟨fun _ h => G.mem_edgeFinset.mpr (M.edgeSet_subset (mem_edges.mp h)), ?_⟩
  rintro e he f hf hne v ⟨hve, hvf⟩
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hve
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hvf
  have ha : M.Adj v a := mem_edges.mp he
  have hb : M.Adj v b := mem_edges.mp hf
  exact hne (by rw [hM.eq_of_adj_left ha hb])

/-- An edge matching has a subgraph with precisely the covered vertices. -/
def asSubgraph {C : Finset (Sym2 V)} (h : IsEdgeMatching G C) : G.Subgraph where
  verts := ↑(matchedFinset C)
  Adj x y := s(x,y) ∈ C
  adj_sub hxy := G.mem_edgeFinset.mp (h.1 hxy)
  edge_vert {x y} hxy := mem_filter.mpr ⟨mem_univ _, _, hxy, Sym2.mem_iff.mpr (.inl rfl)⟩
  symm := ⟨fun x y hxy => by rw [Sym2.eq_swap]; exact hxy⟩

theorem asSubgraph_matching {C : Finset (Sym2 V)} (h : IsEdgeMatching G C) :
    (asSubgraph h).IsMatching := by
  intro v hv
  obtain ⟨_, e, he, hve⟩ := mem_filter.mp (show v ∈ matchedFinset C from hv)
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  exact ⟨w, he, fun _ hw => edgeMatching_eq_of_mk_mem h hw he⟩

theorem asSubgraph_edges {C : Finset (Sym2 V)} (h : IsEdgeMatching G C) :
    (asSubgraph h).edgeSet = (C : Set (Sym2 V)) := by
  ext e
  obtain ⟨x,y⟩ := e
  rfl

/-- Connect the solver's optimality predicate to the number used in
the Gallai–Edmonds theorem. The latter is a specification only. -/
theorem maximum_size {M : G.Subgraph} (hM : IsMaximumMatching M) :
    M.edgeSet.ncard = maxMatchingSize G := by
  have h := SimpleGraph.Subgraph.isMaximumMatching_iff_ncard.mp hM
  apply le_antisymm
  · rw [← card_edges M]
    exact matching_card_le_max G (as_edge_matching h.1)
  · obtain ⟨C, hC, hc⟩ := exists_isMaxEdgeMatching G
    have hu := h.2 (asSubgraph hC) (asSubgraph_matching hC)
    rwa [asSubgraph_edges, Set.ncard_coe_finset, hc] at hu

theorem maximum_edges {M : G.Subgraph} (hM : IsMaximumMatching M) :
    IsMaxEdgeMatching G (edges M) :=
  ⟨as_edge_matching hM.isMatching, (card_edges M).trans (maximum_size hM)⟩

/-- The matching edges destroyed on removing U. -/
def lost (M : Finset (Sym2 V)) (U : Finset V) :=
  M.filter fun e => ∃ a ∈ U, a ∈ e

theorem lost_le {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) (U : Finset V) :
    (lost M U).card ≤ U.card := by
  have ex (e : ↥(lost M U)) : ∃ a : ↥U, a.val ∈ e.val := by
    obtain ⟨_, a, ha, he⟩ := mem_filter.mp e.property
    exact ⟨⟨a,ha⟩,he⟩
  choose f hf using ex
  apply card_le_card_of_injective (f := f)
  intro e e' heq
  apply Subtype.ext
  by_contra hn
  apply hM.2 _ (mem_filter.mp e.property).1 _ (mem_filter.mp e'.property).1 hn (f e).val
  exact ⟨hf e, heq.symm ▸ hf e'⟩

/-- The unit saved in the ear payment inequality. A missed vertex
can be omitted when counting destroyed edges. An internal matched
edge allows either of its endpoints to be omitted as well. -/
theorem lost_saving {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
    {U : Finset V}
    (save : (∃ x ∈ U, x ∉ matchedFinset M) ∨ (∃ x ∈ U, ∃ y ∈ U, s(x,y) ∈ M)) :
    (lost M U).card + 1 ≤ U.card := by
  have skip : ∃ x ∈ U, ∀ e ∈ M, x ∈ e → ∃ y ∈ U, y ≠ x ∧ y ∈ e := by
    rcases save with ⟨x, hx, hu⟩ | ⟨x, hx, y, hy, hxy⟩
    · exact ⟨x, hx, fun e he hxe =>
        False.elim (hu (mem_filter.mpr ⟨mem_univ _, e, he, hxe⟩))⟩
    · refine ⟨x, hx, ?_⟩
      intro e he hxe
      obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxe
      have hzy := edgeMatching_eq_of_mk_mem hM he hxy
      have adj : G.Adj x y := G.mem_edgeFinset.mp (hM.1 hxy)
      exact ⟨y, hy, adj.ne.symm, Sym2.mem_iff.mpr (.inr hzy.symm)⟩
  obtain ⟨x,hx,hskip⟩ := skip
  have hsub : lost M U ⊆ lost M (U.erase x) := by
    intro e he
    obtain ⟨hm, v, hv, hve⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨hm, ?_⟩
    by_cases h : v = x
    · obtain ⟨y, hy, hne, hye⟩ := hskip e hm (h ▸ hve)
      exact ⟨y, mem_erase.mpr ⟨hne, hy⟩, hye⟩
    · exact ⟨v, mem_erase.mpr ⟨h, hv⟩, hve⟩
  have hs := (card_le_card hsub).trans (lost_le hM (U.erase x))
  exact (Nat.add_le_add_right hs 1).trans_eq (card_erase_add_one hx)

end MAP.Matching
