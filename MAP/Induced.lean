/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Structure

/-!
# Transport matchings between a finite vertex set and an induced graph

Work with a vertex embedding first. This also handles a renumbering of the
vertices when a matching instance is passed to the solver.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Exactly the covered vertices are carried along by an embedding. -/
theorem matched_map (f : W ↪ V) (M : Finset (Sym2 W)) :
    matchedFinset (M.map f.sym2Map) = (matchedFinset M).map f := by
  ext v
  constructor
  · intro hv
    obtain ⟨_, e, he, hve⟩ := mem_filter.mp hv
    obtain ⟨e, hem, rfl⟩ := mem_map.mp he
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hve
    exact mem_map.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, e, hem, hw⟩, rfl⟩
  · intro hv
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hv
    obtain ⟨_, e, he, hwe⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_univ _, f.sym2Map e, (mem_map' _).mpr he,
      Sym2.mem_map.mpr ⟨_, hwe, rfl⟩⟩

omit [DecidableEq V] [DecidableEq W] in
/-- An induced embedding preserves and reflects the matching property. -/
theorem matching_map_iff (f : W ↪ V) (adj : ∀ a b, H.Adj a b ↔ G.Adj (f a) (f b))
    {M : Finset (Sym2 W)} :
    IsEdgeMatching G (M.map f.sym2Map) ↔ IsEdgeMatching H M := by
  have hedge (e : Sym2 W) : f.sym2Map e ∈ G.edgeFinset ↔ e ∈ H.edgeFinset := by
    obtain ⟨a,b⟩ := e
    rw [mem_edgeFinset,mem_edgeFinset]
    exact (adj a b).symm
  constructor
  · intro h
    refine ⟨fun e he => (hedge e).mp (h.1 ((mem_map' _).mpr he)), ?_⟩
    rintro e he e' he' hne w ⟨hw,hw'⟩
    exact h.2 _ ((mem_map' _).mpr he) _ ((mem_map' _).mpr he')
      (f.sym2Map.injective.ne hne) (f w)
      ⟨Sym2.mem_map.mpr ⟨w,hw,rfl⟩, Sym2.mem_map.mpr ⟨w,hw',rfl⟩⟩
  · intro h
    constructor
    · intro e he
      obtain ⟨e,hem,rfl⟩ := mem_map.mp he
      exact (hedge e).mpr (h.1 hem)
    · rintro e he e' he' hne v ⟨hv,hv'⟩
      obtain ⟨e,hem,rfl⟩ := mem_map.mp he
      obtain ⟨e',hem',rfl⟩ := mem_map.mp he'
      obtain ⟨w,hw,rfl⟩ := Sym2.mem_map.mp hv
      obtain ⟨w',hw',hww⟩ := Sym2.mem_map.mp hv'
      obtain rfl := f.injective hww
      exact h.2 e hem e' hem' (fun h => hne (congrArg _ h)) w' ⟨hw,hw'⟩

omit [DecidableEq W] in
/-- All edge sets supported on the image come from the smaller graph. -/
theorem exists_map_of_matched_subset (f : W ↪ V) {C : Finset (Sym2 V)}
    (hs : matchedFinset C ⊆ univ.map f) :
    ∃ M : Finset (Sym2 W), M.map f.sym2Map = C := by
  have sub : C ⊆ univ.map f.sym2Map := by
    intro e he
    obtain ⟨a,b⟩ := e
    have mem (x : V) (hx : x ∈ s(a,b)) :=
      mem_map.mp (hs (mem_filter.mpr ⟨mem_univ _,_,he,hx⟩))
    obtain ⟨x,_,rfl⟩ := mem a (by simp)
    obtain ⟨y,_,rfl⟩ := mem b (by simp)
    exact mem_map.mpr ⟨s(x,y),mem_univ _,rfl⟩
  obtain ⟨M,_,hM⟩ := subset_map_iff.mp sub
  exact ⟨M,hM.symm⟩

/-- A maximum matching in an induced graph is exactly a maximum matching
restricted to its image. -/
theorem maxOn_map_iff (f : W ↪ V) (adj : ∀ a b, H.Adj a b ↔ G.Adj (f a) (f b))
    {M : Finset (Sym2 W)} :
    MaxOn G (univ.map f) (M.map f.sym2Map) ↔ IsMaxEdgeMatching H M := by
  have supported (N : Finset (Sym2 W)) : matchedFinset (N.map f.sym2Map) ⊆ univ.map f := by
    rw [matched_map]
    exact map_subset_map.mpr (subset_univ _)
  constructor
  · intro h
    have hM := (matching_map_iff f adj).mp h.1
    refine ⟨hM, le_antisymm (matching_card_le_max H hM) ?_⟩
    obtain ⟨N,hN,hn⟩ := exists_isMaxEdgeMatching H
    simpa only [card_map, hn] using h.2.2 _ ((matching_map_iff f adj).mpr hN) (supported N)
  · intro h
    refine ⟨(matching_map_iff f adj).mpr h.1, supported M, ?_⟩
    intro C hc hs
    obtain ⟨N,rfl⟩ := exists_map_of_matched_subset f hs
    rw [card_map,card_map,h.2]
    exact matching_card_le_max H ((matching_map_iff f adj).mp hc)

/-- The vertex embedding of a finite induced graph. -/
abbrev incl (S : Finset V) : (S : Set V) ↪ V :=
  Function.Embedding.subtype (· ∈ S)

omit [Fintype V] [DecidableEq V] in
theorem map_incl_univ (S : Finset V) : univ.map (incl S) = S := by
  ext v
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_map.mp h
    exact x.property
  · intro h
    exact mem_map.mpr ⟨⟨v,h⟩,mem_univ _,rfl⟩

theorem maxOn_induce_iff {S : Finset V} {M : Finset (Sym2 (S : Set V))} :
    MaxOn G S (M.map (incl S).sym2Map) ↔ IsMaxEdgeMatching (G.induce (S : Set V)) M := by
  have h := maxOn_map_iff (G := G) (H := G.induce (S : Set V)) (M := M) (incl S)
    (fun _ _ => Iff.rfl)
  rwa [map_incl_univ] at h

theorem exists_maxOn_of_induce (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ C, MaxOn G S C ∧ C.card = maxMatchingSize (G.induce (S : Set V)) := by
  obtain ⟨M,hM⟩ := exists_isMaxEdgeMatching (G.induce (S : Set V))
  exact ⟨_, maxOn_induce_iff.mpr hM, (card_map _).trans hM.2⟩

theorem MaxOn.card_induce {S : Finset V} {C : Finset (Sym2 V)} (h : MaxOn G S C) :
    C.card = maxMatchingSize (G.induce (S : Set V)) := by
  obtain ⟨N,hN,hn⟩ := exists_maxOn_of_induce G S
  rw [← hn]
  exact le_antisymm (hN.2.2 _ h.1 h.2.1) (h.2.2 _ hN.1 hN.2.1)

/-- Feasibility of a prescribed covered set is invariant under an
induced embedding. -/
theorem exists_matching_map_iff (f : W ↪ V)
    (adj : ∀ a b, H.Adj a b ↔ G.Adj (f a) (f b)) (T : Finset W) :
    (∃ N, IsEdgeMatching H N ∧ matchedFinset N = T) ↔
      ∃ M, IsEdgeMatching G M ∧ matchedFinset M = T.map f := by
  constructor
  · rintro ⟨N,hN,hn⟩
    exact ⟨_, (matching_map_iff _ adj).mpr hN, by rw [matched_map, hn]⟩
  · rintro ⟨M,hM,hm⟩
    have hs : matchedFinset M ⊆ univ.map f := by
      rw [hm]
      exact map_subset_map.mpr (subset_univ _)
    obtain ⟨N,rfl⟩ := exists_map_of_matched_subset _ hs
    rw [matched_map] at hm
    exact ⟨N, (matching_map_iff _ adj).mp hM, map_injective f hm⟩

/-- A perfect matching of an induced graph can be represented in the
original vertex type by specifying its covered vertices. -/
theorem perfect_induce_iff (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∃ N, IsPerfEdgeMatching (G.induce (S : Set V)) N) ↔
      ∃ M, IsEdgeMatching G M ∧ matchedFinset M = S := by
  have h := exists_matching_map_iff (G := G) (H := G.induce (S : Set V)) (incl S)
    (fun _ _ => Iff.rfl) univ
  rw [map_incl_univ] at h
  exact h

/-- Deletion witnesses for a factor-critical graph, in its own vertex type. -/
theorem factorCritical_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsFactorCritical G ↔ Nonempty V ∧
      ∀ v : V, ∃ M, IsEdgeMatching G M ∧ matchedFinset M = univ.erase v := by
  exact and_congr_right fun _ => forall_congr' fun v => perfect_induce_iff G (univ.erase v)

/-- Deletion witnesses for a factor-critical component, in the ambient
vertex type. -/
theorem factorCritical_induce_iff (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    IsFactorCritical (G.induce (S : Set V)) ↔ S.Nonempty ∧
      ∀ v ∈ S, ∃ M, IsEdgeMatching G M ∧ matchedFinset M = S.erase v := by
  have mapped (v : (S : Set V)) := exists_matching_map_iff (G := G)
    (H := G.induce (S : Set V)) (incl S) (fun _ _ => Iff.rfl) (univ.erase v)
  simp only [map_erase, map_incl_univ] at mapped
  rw [factorCritical_iff]
  constructor
  · rintro ⟨⟨a⟩,h⟩
    exact ⟨⟨a.val,a.property⟩, fun v hv => (mapped ⟨v,hv⟩).mp (h _)⟩
  · rintro ⟨⟨a,ha⟩,h⟩
    exact ⟨⟨⟨a,ha⟩⟩, fun v => (mapped v).mpr (h v.val v.property)⟩

end MAP.Matching
