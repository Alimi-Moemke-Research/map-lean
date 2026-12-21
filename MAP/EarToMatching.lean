/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SplitPath
import MAP.Split
import MAP.Expose
import MAP.Induced

/-!
# A perfect matching from a prescribed alternating ear

Keep the original matching away from the internal vertices of the ear.
Between the two copies of the root, pair successive vertices of the
lifted path, starting with the first prescribed attachment.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {r x : V} {M N : Finset (Sym2 V)}
    {H : SimpleGraph (Option V)} [DecidableRel H.Adj]
    {L : List V} {U : Finset V}
    (hm : IsEdgeMatching G M) (hcov : matchedFinset M = univ.erase r)
    (hi : ∀ a b, a ≠ r → b ≠ r → G.Adj a b → H.Adj (some a) (some b))

include hm hcov hi in
/-- A union of complete pairs can be set aside without disturbing
any of the partners outside it. -/
private theorem matchable_outside (hu : Paired M U) :
    Matchable H ((univ.erase r \ U).map Function.Embedding.some) := by
  have closed (a) (ha : a ∈ U) (b) (hab : s(a,b) ∈ M) : b ∈ U := by
    obtain ⟨c,hc,hac⟩ := hu a ha
    exact (edgeMatching_eq_of_mk_mem hm hac hab) ▸ hc
  obtain ⟨P,hP,hcover⟩ := restrict_complement hm closed
  rw [hcov] at hcover
  refine ⟨_,map_matching_on Function.Embedding.some hP ?_,?_⟩
  · intro a b hab
    have ne (v : V) (hv : v ∈ s(a,b)) : v ≠ r := by
      have h : v ∈ matchedFinset P := mem_filter.mpr ⟨mem_univ _,_,hab,hv⟩
      rw [hcover] at h
      exact (mem_erase.mp (mem_sdiff.mp h).1).1
    exact hi _ _ (ne _ (Sym2.mem_mk_left ..)) (ne _ (Sym2.mem_mk_right ..))
      (G.mem_edgeFinset.mp (hP.1 hab))
  · rw [matched_map,hcover]

include hm hcov hi in
/-- Each complete-pair chain in G with the prescribed attachments yields
a perfect matching in H. We only need that its internal vertices form
a union of complete pairs and that the chain has even order. -/
theorem matchable_of_split_chain (hp : Paired M (x :: L).toFinset)
    (hc : (x :: L).IsChain G.Adj) (he : Even (x :: L).length)
    (hnd : (x :: L).Nodup) (hr : r ∉ x :: L)
    (hx : H.Adj none (some x))
    (hlast : H.Adj (some ((x :: L).getLast (List.cons_ne_nil _ _))) (some r)) :
    Matchable H univ := by
  let chain := none :: ((x :: L) ++ [r]).map some
  have hadj : chain.IsChain H.Adj := by
    refine List.isChain_cons_cons.mpr ⟨hx,?_⟩
    change (((x :: L) ++ [r]).map some).IsChain H.Adj
    refine (List.isChain_map _).mpr (List.isChain_append.mpr ⟨?_,by simp,?_⟩)
    · exact hc.imp_of_mem_imp fun a b ha hb =>
        hi a b (fun h => hr (h ▸ ha)) (fun h => hr (h ▸ hb))
    · rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x L)]
      simpa using hlast
  have hsimple : chain.Nodup := by
    have h : ((x :: L) ++ [r]).Nodup := by
      refine List.nodup_append.mpr ⟨hnd,by simp,?_⟩
      intro a ha b hb
      obtain rfl := List.mem_singleton.mp hb
      exact fun he => hr (he ▸ ha)
    exact List.nodup_cons.mpr ⟨by simp,h.map (fun _ _ h => Option.some.inj h)⟩
  have heven : Even chain.length := by
    simp only [chain,Nat.even_iff,List.length_cons,List.length_map,List.length_append,
      List.length_nil] at he ⊢
    omega
  let U := univ.erase r \ (x :: L).toFinset
  have outside : Matchable H (U.map Function.Embedding.some) :=
    matchable_outside hm hcov hi hp
  have inside := matchable_even_chain hadj hsimple heven
  have mem (a : V) : some a ∈ chain.toFinset ↔ a ∉ U := by
    by_cases ha : a = r <;> simp [chain,U,ha]
    by_cases hax : a = x <;> simp [hax]
  have hd : Disjoint chain.toFinset (U.map Function.Embedding.some) := by
    refine disjoint_right.mpr fun y hy => ?_
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
    exact fun h => (mem a).mp h ha
  have hu : chain.toFinset ∪ U.map Function.Embedding.some = univ := by
    apply eq_univ_of_forall
    rintro (_ | a)
    · exact mem_union_left _ (List.mem_toFinset.mpr List.mem_cons_self)
    by_cases ha : a ∈ U
    · exact mem_union_right _ (mem_map.mpr ⟨a,ha,rfl⟩)
    · exact mem_union_left _ ((mem a).mpr ha)
  rw [← hu]
  exact inside.union outside hd

include hm hcov hi in
/-- Converse to split_path when every adjacency away from the root
survives in the split graph. -/
theorem matchable_of_split_path (hnd : (x :: L).Nodup) (hr : r ∉ x :: L)
    (hn : IsEdgeMatching G N) (hp : AlternatingPairs M N r (x :: L))
    (hx : H.Adj none (some x))
    (hlast : H.Adj (some ((x :: L).getLast (List.cons_ne_nil _ _))) (some r)) :
    Matchable H univ :=
  matchable_of_split_chain hm hcov hi hp.paired (hp.chain hm hn).left_of_append hp.even
    hnd hr hx hlast

include hm hcov hi in
/-- A perfect matching test decides whether there is an alternating
path joining the two prescribed types of root attachment. -/
theorem split_path_iff (hroot : ¬ H.Adj none (some r))
    (hproj : ∀ a b, H.Adj (some a) (some b) → G.Adj a b) :
    Matchable H univ ↔
      ∃ (x : V) (l : List V) (N : Finset (Sym2 V)), H.Adj none (some x) ∧
        (x :: l).Nodup ∧ r ∉ x :: l ∧ IsEdgeMatching G N ∧
        AlternatingPairs M N r (x :: l) ∧
        H.Adj (some ((x :: l).getLast (List.cons_ne_nil _ _))) (some r) := by
  constructor
  · rintro ⟨P,hP,hfull⟩
    exact split_path hm hcov hroot hproj hP hfull
  · rintro ⟨x,l,N,hx,hnd,hr,hn,hp,hlast⟩
    exact matchable_of_split_path hm hcov hi hnd hr hn hp hx hlast

end MAP.Matching
