/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.OddEar

/-!
# Building odd ears from a fixed matching

Trace the alternating suffix of Lemma 5.1 backwards. Starting at a
vertex missed by the second matching, follow first the fixed matching
and then the second. Stop on first hitting the old set. Removing each
completed pair from the unvisited set makes simplicity and termination
explicit. Both attachments may be the same old vertex.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {M N : Finset (Sym2 V)} {S T U : Finset V}
    {a b x y z : V} {L : List V}

/-- Every vertex of U has its matching partner in U. -/
def Paired (M : Finset (Sym2 V)) (U : Finset V) : Prop :=
  ∀ x ∈ U, ∃ y ∈ U, s(x,y) ∈ M

omit [Fintype V] in
theorem paired_pair (hxy : s(x,y) ∈ M) : Paired M {x,y} := by
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · exact ⟨y,by simp,hxy⟩
  · obtain rfl := mem_singleton.mp hv
    exact ⟨x,by simp,by rwa [Sym2.eq_swap]⟩

omit [Fintype V] in
theorem paired_union (hs : Paired M S) (ht : Paired M T) : Paired M (S ∪ T) := by
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · obtain ⟨w,hw,hvw⟩ := hs v hv
    exact ⟨_,mem_union_left _ hw,hvw⟩
  · obtain ⟨w,hw,hvw⟩ := ht v hv
    exact ⟨_,mem_union_right _ hw,hvw⟩

theorem paired_sdiff (hm : IsEdgeMatching G M)
    (hs : Paired M S) (ht : Paired M T) : Paired M (S \ T) := by
  intro v hv
  obtain ⟨hvs,hvt⟩ := mem_sdiff.mp hv
  obtain ⟨w,hw,hvw⟩ := hs v hvs
  refine ⟨w,mem_sdiff.mpr ⟨hw,?_⟩,hvw⟩
  intro hwt
  obtain ⟨u,hu,hwu⟩ := ht w hwt
  rw [Sym2.eq_swap] at hvw
  exact hvt ((edgeMatching_eq_of_mk_mem hm hwu hvw) ▸ hu)

theorem paired_of_covered (he : matchedFinset M = U) : Paired M U := by
  subst U
  intro x hx
  obtain ⟨_,e,he,hxe⟩ := mem_filter.mp hx
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hxe
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,_,he,Sym2.mem_mk_right ..⟩,he⟩

/-- An alternating list of complete M-pairs. The last N-edge goes
to the old vertex b, which is not included in the list. -/
inductive AlternatingPairs (M N : Finset (Sym2 V)) (b : V) : List V → Prop
  | last {x y : V} (first : s(x,y) ∈ M) (exit : s(y,b) ∈ N) :
      AlternatingPairs M N b [x,y]
  | step {x y z : V} {l : List V} (first : s(x,y) ∈ M) (link : s(y,z) ∈ N)
      (rest : AlternatingPairs M N b (z :: l)) :
      AlternatingPairs M N b (x :: y :: z :: l)

omit [Fintype V] [DecidableEq V] in
theorem AlternatingPairs.even (h : AlternatingPairs M N b L) : Even L.length := by
  induction h with
  | last => exact ⟨1,rfl⟩
  | step _ _ _ ih =>
    simp only [Nat.even_iff,List.length_cons] at ih ⊢
    omega

omit [Fintype V] in
theorem AlternatingPairs.paired (h : AlternatingPairs M N b L) : Paired M L.toFinset := by
  induction h with
  | last first _ => simpa using paired_pair first
  | step first _ _ ih =>
    simpa only [List.toFinset_cons,insert_union,singleton_union] using paired_union (paired_pair first) ih

omit [DecidableEq V] in
theorem AlternatingPairs.chain (h : AlternatingPairs M N b L)
    (hm : IsEdgeMatching G M) (hn : IsEdgeMatching G N) :
    (L ++ [b]).IsChain G.Adj := by
  induction h with
  | last first exit =>
    exact List.isChain_cons_cons.mpr ⟨G.mem_edgeFinset.mp (hm.1 first),
      List.isChain_pair.mpr (G.mem_edgeFinset.mp (hn.1 exit))⟩
  | step first link _ ih =>
    exact List.isChain_cons_cons.mpr ⟨G.mem_edgeFinset.mp (hm.1 first),
      List.isChain_cons_cons.mpr ⟨G.mem_edgeFinset.mp (hn.1 link),ih⟩⟩

omit [DecidableEq V] in
theorem AlternatingPairs.exit (h : AlternatingPairs M N b L) (hn : IsEdgeMatching G N) :
    ∃ v ∈ L, G.Adj b v := by
  induction h with
  | last _ exit => exact ⟨_, by simp, (show G.Adj _ _ from G.mem_edgeFinset.mp (hn.1 exit)).symm⟩
  | step _ _ _ ih =>
    obtain ⟨v,hv,hbv⟩ := ih
    exact ⟨v,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv),hbv⟩

/-- Follow complete pairs until the first visit to S. In the remaining
set U, x still has its M-partner but has lost its N-partner. All other
vertices can follow N either within U or into S. -/
theorem trace_alternating_pairs (hm : IsEdgeMatching G M) (hn : IsEdgeMatching G N)
    (hu : Paired M U) (hx : x ∈ U) (hmiss : ∀ w ∈ U, s(x,w) ∉ N)
    (hcover : ∀ v ∈ U, v ≠ x → ∃ w ∈ U ∪ S, s(v,w) ∈ N) :
    ∃ b ∈ S, ∃ l : List V, (x :: l).Nodup ∧ (x :: l).toFinset ⊆ U ∧
      AlternatingPairs M N b (x :: l) := by
  induction U using Finset.strongInductionOn generalizing x with
  | _ U ih =>
    obtain ⟨y,hy,hxy⟩ := hu x hx
    have hne := (show G.Adj x y from G.mem_edgeFinset.mp (hm.1 hxy)).ne
    obtain ⟨z,hz,hyz⟩ := hcover y hy hne.symm
    have pair : ({x,y} : Finset V) ⊆ U := insert_subset hx (singleton_subset_iff.mpr hy)
    by_cases hzS : z ∈ S
    · exact ⟨z,hzS,[y],by simp [hne],by simpa using pair,.last hxy hyz⟩
    have hzU := (mem_union.mp hz).resolve_right hzS
    have hzx : z ≠ x := by
      intro hz'
      subst z
      exact hmiss y hy (by rwa [Sym2.eq_swap])
    have hzy := (show G.Adj y z from G.mem_edgeFinset.mp (hn.1 hyz)).ne.symm
    let W := U \ {x,y}
    have hW : W ⊂ U := sdiff_ssubset pair (by simp)
    have hzW : z ∈ W := mem_sdiff.mpr ⟨hzU,by simp [hzx,hzy]⟩
    have hmiss' (w : V) (hw : w ∈ W) (hzw : s(z,w) ∈ N) : False := by
      rw [Sym2.eq_swap] at hyz
      have hw' := edgeMatching_eq_of_mk_mem hn hzw hyz
      exact (mem_sdiff.mp hw).2 (by simp [hw'])
    have hcover' (v : V) (hv : v ∈ W) (hvz : v ≠ z) :
        ∃ w ∈ W ∪ S, s(v,w) ∈ N := by
      obtain ⟨hvu,hvxy⟩ := mem_sdiff.mp hv
      have hvx : v ≠ x := fun h => hvxy (by simp [h])
      obtain ⟨w,hw,hvw⟩ := hcover v hvu hvx
      refine ⟨w,?_,hvw⟩
      rcases mem_union.mp hw with hw | hw
      · apply mem_union_left
        refine mem_sdiff.mpr ⟨hw,?_⟩
        intro hw'
        rw [Sym2.eq_swap] at hvw
        rcases mem_insert.mp hw' with rfl | hw'
        · exact hmiss v hvu hvw
        · obtain rfl := mem_singleton.mp hw'
          exact hvz (edgeMatching_eq_of_mk_mem hn hvw hyz)
      · exact mem_union_right _ hw
    obtain ⟨b,hb,l,hnd,hsub,hpath⟩ :=
      ih W hW (paired_sdiff hm hu (paired_pair hxy)) hzW hmiss' hcover'
    have havoid (v : V) (hv : v ∈ ({x,y} : Finset V)) : v ∉ z :: l :=
      fun h => (mem_sdiff.mp (hsub (List.mem_toFinset.mpr h))).2 hv
    have hnx := havoid x (by simp)
    have hny := havoid y (by simp)
    refine ⟨b,hb,y :: z :: l,?_,?_,.step hxy hyz hpath⟩
    · exact List.nodup_cons.mpr ⟨fun h => (List.mem_cons.mp h).elim hne hnx,
        List.nodup_cons.mpr ⟨hny,hnd⟩⟩
    · rw [List.toFinset_cons,List.toFinset_cons]
      exact insert_subset hx (insert_subset hy (hsub.trans sdiff_subset))

/-- The suffix after the last visit to S, read from a prescribed outside
vertex x towards S. Its internal vertices are precisely the new pairs. -/
theorem alternating_suffix
    (fc : ∀ v ∈ T, Matchable G (T.erase v))
    (hm : IsEdgeMatching G M) (hp : Paired M (T \ S)) (hx : x ∈ T \ S) :
    ∃ b ∈ S, ∃ l : List V, (x :: l).Nodup ∧ (x :: l).toFinset ⊆ T \ S ∧
      ∃ N, IsEdgeMatching G N ∧ AlternatingPairs M N b (x :: l) := by
  obtain ⟨N,hn,hN⟩ := fc x (mem_sdiff.mp hx).1
  have hmiss (w : V) (_ : w ∈ T \ S) (hxw : s(x,w) ∈ N) : False := by
    have hc : x ∈ matchedFinset N :=
      mem_filter.mpr ⟨mem_univ _,_,hxw,Sym2.mem_mk_left ..⟩
    rw [hN] at hc
    exact notMem_erase _ _ hc
  have hcover (v : V) (hv : v ∈ T \ S) (hvx : v ≠ x) :
      ∃ w ∈ (T \ S) ∪ S, s(v,w) ∈ N := by
    obtain ⟨w,hw,hvw⟩ := paired_of_covered hN v
      (mem_erase.mpr ⟨hvx,(mem_sdiff.mp hv).1⟩)
    refine ⟨w,?_,hvw⟩
    by_cases hwS : w ∈ S
    · exact mem_union_right _ hwS
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_erase.mp hw).2,hwS⟩)
  obtain ⟨b,hb,l,hnd,hsub,hpath⟩ := trace_alternating_pairs hm hn hp hx hmiss hcover
  exact ⟨b,hb,l,hnd,hsub,N,hn,hpath⟩

/-- An odd ear whose internal vertices are distinct, new, and paired
in order by the fixed matching M. S and U are the built sets before
and after the extension. -/
def EarStep (G : SimpleGraph V) [DecidableRel G.Adj] (M : Finset (Sym2 V))
    (S U : Finset V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ x : V, ∃ l : List V,
    G.Adj a x ∧ (x :: l).Nodup ∧ Disjoint S (x :: l).toFinset ∧
    U = S ∪ (x :: l).toFinset ∧
    ∃ N, IsEdgeMatching G N ∧ AlternatingPairs M N b (x :: l)

theorem EarStep.strict (h : EarStep G M S U) : S ⊂ U := by
  obtain ⟨_,_,_,_,x,l,_,_,hd,rfl,_⟩ := h
  have hx : x ∈ (x :: l).toFinset := by simp
  exact (ssubset_iff_of_subset subset_union_left).mpr
    ⟨x,mem_union_right _ hx,disjoint_right.mp hd hx⟩

/-- This exposes the ear as the ordinary odd chain used by Lemma 5.1. -/
theorem EarStep.chain (hm : IsEdgeMatching G M) (h : EarStep G M S U) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ L : List V, (a :: (L ++ [b])).IsChain G.Adj ∧
      Disjoint S L.toFinset ∧ L.Nodup ∧ Even L.length ∧ Paired M L.toFinset ∧
      L ≠ [] ∧ U = S ∪ L.toFinset := by
  obtain ⟨a,ha,b,hb,x,l,hax,hnd,hd,rfl,N,hn,hpath⟩ := h
  exact ⟨a,ha,b,hb,x :: l,List.isChain_cons_cons.mpr ⟨hax,hpath.chain hm hn⟩,
    hd,hnd,hpath.even,hpath.paired,List.cons_ne_nil _ _,rfl⟩

theorem EarStep.factorCritical (h : EarStep G M S U) (hm : IsEdgeMatching G M)
    (hs : IsFactorCritical (G.induce (S : Set V))) :
    IsFactorCritical (G.induce (U : Set V)) := by
  obtain ⟨_,ha,_,hb,_,hc,hd,hn,he,_,_,rfl⟩ := h.chain hm
  exact factorCritical_add_odd_ear hs ha hb hc hd hn he

/-- A first suffix from any outside vertex certifies an edge back to S.
Start a second suffix at the outside end of that edge and close the ear
with the edge itself. This avoids a separate connectivity hypothesis. -/
theorem exists_earStep
    (fc : ∀ v ∈ T, Matchable G (T.erase v))
    (hm : IsEdgeMatching G M) (hp : Paired M (T \ S)) (hs : S ⊂ T) :
    ∃ U, EarStep G M S U ∧ U ⊆ T ∧ Paired M (T \ U) := by
  obtain ⟨v,hv,hvs⟩ := (ssubset_iff_of_subset hs.1).mp hs
  obtain ⟨a,ha,_,_,hsub,_,hn,hpath⟩ :=
    alternating_suffix fc hm hp (mem_sdiff.mpr ⟨hv,hvs⟩)
  obtain ⟨x,hx,hax⟩ := hpath.exit hn
  obtain ⟨b,hb,l,hnd,hsub',N,hN,hpath'⟩ :=
    alternating_suffix fc hm hp (hsub (List.mem_toFinset.mpr hx))
  have hd : Disjoint S (x :: l).toFinset :=
    disjoint_right.mpr fun _ hy => (mem_sdiff.mp (hsub' hy)).2
  refine ⟨S ∪ (x :: l).toFinset, ⟨a,ha,b,hb,x,l,hax,hnd,hd,rfl,N,hN,hpath'⟩,
    union_subset hs.1 (hsub'.trans sdiff_subset),?_⟩
  have heq : T \ (S ∪ (x :: l).toFinset) = (T \ S) \ (x :: l).toFinset := by
    ext y
    simp only [mem_sdiff,mem_union,not_or,and_assoc]
  rw [heq]
  exact paired_sdiff hm hp hpath'.paired

/-- Every unfinished set closed under the fixed pairing admits a
sequence of odd ears covering the remaining vertices. -/
theorem ear_completion {S : Finset V}
    (fc : ∀ v ∈ T, Matchable G (T.erase v))
    (hm : IsEdgeMatching G M) (hp : Paired M (T \ S)) (hs : S ⊆ T) :
    Relation.ReflTransGen (EarStep G M) S T := by
  by_cases eq : S = T
  · subst S
    exact .refl
  obtain ⟨U,step,hu,hp'⟩ := exists_earStep fc hm hp (Finset.ssubset_iff_subset_ne.mpr ⟨hs,eq⟩)
  exact .head step (ear_completion fc hm hp' hu)
termination_by T.card - S.card
decreasing_by
  have := card_lt_card step.strict
  have := card_le_card hu
  omega

/-- The converse direction of the odd ear characterization with a
prescribed root and a prescribed matching missing only that root. -/
theorem ear_decomposition_induce
    (hc : IsFactorCritical (G.induce (T : Set V))) {r : V} (hr : r ∈ T)
    (hm : IsEdgeMatching G M) (hcov : matchedFinset M = T.erase r) :
    Relation.ReflTransGen (EarStep G M) {r} T := by
  refine ear_completion ((factorCritical_induce_iff G T).mp hc).2 hm
    (paired_of_covered ?_) (singleton_subset_iff.mpr hr)
  rwa [sdiff_singleton_eq_erase]

theorem ear_decomposition (hc : IsFactorCritical G) (r : V)
    (hm : IsEdgeMatching G M) (hcov : matchedFinset M = univ.erase r) :
    Relation.ReflTransGen (EarStep G M) {r} univ := by
  refine ear_completion (fun v _ => ((factorCritical_iff G).mp hc).2 v) hm
    (paired_of_covered ?_) (subset_univ _)
  rwa [sdiff_singleton_eq_erase]

/-- Every prefix of such a decomposition is itself factor-critical. -/
theorem factorCritical_of_ear_steps (hm : IsEdgeMatching G M)
    (hs : IsFactorCritical (G.induce (S : Set V)))
    (path : Relation.ReflTransGen (EarStep G M) S T) :
    IsFactorCritical (G.induce (T : Set V)) := by
  induction path with
  | refl => exact hs
  | tail _ step ih => exact step.factorCritical hm ih

/-- Odd ear characterization on the original vertex type, including singleton
graphs. The witness is a fixed matching used by the entire ear sequence. -/
theorem factorCritical_iff_ear_decomposition (r : V) :
    IsFactorCritical G ↔ ∃ M, IsEdgeMatching G M ∧
      Relation.ReflTransGen (EarStep G M) {r} univ := by
  constructor
  · intro hc
    obtain ⟨M,hm,hcov⟩ := ((factorCritical_iff G).mp hc).2 r
    exact ⟨M,hm,ear_decomposition hc r hm hcov⟩
  · rintro ⟨M,hm,path⟩
    have hs : IsFactorCritical (G.induce (↑({r} : Finset V) : Set V)) := by
      refine (factorCritical_induce_iff G _).mpr ⟨⟨r,mem_singleton_self _⟩,?_⟩
      intro v hv
      obtain rfl := mem_singleton.mp hv
      exact ⟨∅,⟨empty_subset _,fun _ h => (notMem_empty _ h).elim⟩,by simp [matchedFinset]⟩
    have hu := factorCritical_of_ear_steps hm hs path
    exact (factorCritical_iff G).mpr ⟨⟨r⟩,fun v =>
      ((factorCritical_induce_iff G univ).mp hu).2 v (mem_univ _)⟩

end MAP.Matching
