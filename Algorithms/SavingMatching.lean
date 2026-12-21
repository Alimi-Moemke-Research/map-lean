/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QueriesSpec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# A matching through a prescribed edge, missing the root

We isolate the root and the endpoints of the prescribed edge, compute
a maximum matching on the remaining vertices, and put the edge back.
The names in the returned list refer to the original graph.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

abbrev encEdge := encProd encNat encNat
abbrev encEdges := encList encEdge

def through (H : Cslib.Complexity.Graph) (r : ℕ) (e : ℕ × ℕ) : List (ℕ × ℕ) :=
  e :: (isolate H [r,e.1,e.2]).maximumMatching

attribute [local fun_prop] isolate_polytime Cslib.Complexity.Graph.computableInPolyTime_maximumMatching

@[fun_prop] theorem through_polytime :
    ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ × ℕ =>
      through x.1.1 x.1.2 x.2)
      (encProd (encProd encGraph encNat) encEdge) encEdges := by
  unfold through
  fun_prop

variable {V : Type} [Fintype V] [DecidableEq V]
    {J : SimpleGraph V} [DecidableRel J.Adj]
    {r w v : V} {Q P : Finset (Sym2 V)}

private theorem restore (hP : IsEdgeMatching J P) (hcov : matchedFinset P = univ.erase r)
    (he : s(w,v) ∈ P) (hQ : MaxOn J (univ.erase r \ {w,v}) Q) :
    IsEdgeMatching J (insert s(w,v) Q) ∧ matchedFinset (insert s(w,v) Q) = univ.erase r := by
  have ha := J.mem_edgeFinset.mp (hP.1 he)
  have miss (x : V) (hx : x ∈ ({w,v} : Finset V)) : x ∉ matchedFinset Q :=
    fun h => (mem_sdiff.mp (hQ.2.1 h)).2 hx
  obtain ⟨hm,hc⟩ := add_prescribed ha hQ.1 (miss w (by simp)) (miss v (by simp))
  have sub : matchedFinset (P.erase s(w,v)) ⊆ univ.erase r \ {w,v} := by
    intro x hx
    obtain ⟨_,e,hed,hxe⟩ := mem_filter.mp hx
    obtain ⟨hne,he'⟩ := mem_erase.mp hed
    refine mem_sdiff.mpr ⟨hcov ▸ mem_filter.mpr ⟨mem_univ _,_,he',hxe⟩,?_⟩
    exact fun hv => hP.2 _ he' _ he hne x ⟨hxe,by simpa [Sym2.mem_iff] using hv⟩
  have hle := hQ.2.2 _ (edgeMatching_subset hP (erase_subset _ _)) sub
  refine ⟨hm,eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨_,e,hed,hxe⟩ := mem_filter.mp hx
    rcases mem_insert.mp hed with rfl | hed
    · rw [← hcov]
      exact mem_filter.mpr ⟨mem_univ _,_,he,hxe⟩
    · exact (mem_sdiff.mp (hQ.2.1 (mem_filter.mpr ⟨mem_univ _,_,hed,hxe⟩))).1
  · rw [← hcov,matchedFinset_card_eq_two_mul hP,matchedFinset_card_eq_two_mul hm]
    have := card_erase_add_one he
    omega

variable (H : Cslib.Complexity.Graph) (key : V ≃ {i // i ∈ H.vertices})
    (hadj : ∀ a b, J.Adj a b ↔ H.induced.Adj (key a) (key b))

include hadj in
private theorem after_isolate (xs : List ℕ) (S : Finset V)
    (hx : ∀ i, i ∈ S ↔ (key i).val ∉ xs) :
    ∃ Q, MaxOn J S Q ∧
      ∀ p q, ((key p).val,(key q).val) ∈ (isolate H xs).maximumMatching ∨
        ((key q).val,(key p).val) ∈ (isolate H xs).maximumMatching ↔ s(p,q) ∈ Q := by
  let f := key.toEmbedding
  have hall : univ.map f = univ := by
    refine eq_univ_of_forall fun v => ?_
    obtain ⟨u,rfl⟩ := key.surjective v
    exact mem_map.mpr ⟨u,mem_univ _,rfl⟩
  have hs : ∀ i : {i // i ∈ H.vertices}, i ∈ S.map f ↔ i.val ∉ xs := by
    intro i
    obtain ⟨u,rfl⟩ := key.surjective i
    exact (mem_map' f).trans (hx u)
  have hc : MaxOn H.induced (S.map f) (afterEdges H xs) := matchingAfter_maxOn H xs _ hs
  obtain ⟨Q,hq⟩ := exists_map_of_matched_subset f (C := afterEdges H xs)
    (by rw [hall]; exact subset_univ _)
  rw [← hq] at hc
  refine ⟨Q,⟨(matching_map_iff f hadj).mp hc.1,?_,?_⟩,?_⟩
  · simpa only [matched_map,map_subset_map] using hc.2.1
  · intro P hp hsub
    have hh := hc.2.2 _ ((matching_map_iff f hadj).mpr hp)
      (by rw [matched_map,map_subset_map]; exact hsub)
    simpa only [card_map] using hh
  · intro p q
    rw [← mem_map' f.sym2Map,hq]
    let K := isolate H xs
    exact ((mem_edges (M := K.maximumMatchingSubgraph) (e := s(key p,key q))).trans
      (Cslib.Complexity.Graph.maximumMatchingSubgraph_adj_iff K _ _)).symm

include hadj in
theorem through_spec (h : ∃ P, IsEdgeMatching J P ∧ matchedFinset P = univ.erase r ∧
    s(w,v) ∈ P) :
    let es := through H (key r).val ((key w).val,(key v).val)
    ∃ P, IsEdgeMatching J P ∧ matchedFinset P = univ.erase r ∧ s(w,v) ∈ P ∧
      ∀ p q, ((key p).val,(key q).val) ∈ es ∨ ((key q).val,(key p).val) ∈ es ↔
        s(p,q) ∈ P := by
  obtain ⟨P,hP,hcov,he⟩ := h
  obtain ⟨Q,hQ,hmem⟩ := after_isolate H key hadj [(key r).val,(key w).val,(key v).val]
    (univ.erase r \ {w,v}) (by intro i; simp [Subtype.val_inj])
  obtain ⟨hm,hc⟩ := restore hP hcov he hQ
  refine ⟨_,hm,hc,mem_insert_self ..,?_⟩
  intro p q
  rw [mem_insert,Sym2.eq_iff,← hmem]
  simp only [through,List.mem_cons,Prod.ext_iff,Subtype.val_inj,key.injective.eq_iff]
  rw [or_or_or_comm,and_comm (a := q = w) (b := p = v)]

end MAP.Backend.Saving
