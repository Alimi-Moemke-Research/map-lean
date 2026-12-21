/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevExchange
public import MAP.Allowed
public import MAP.Expose

/-!
# A balanced family of components with allowed exits

Only components reached by the original matching enter the sink.
The same exchange gives a matching with two prescribed holes here
and in the flexibility step.
-/

@[expose] public section
namespace MAP.RevExchange

open Finset MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {A C F K W : Finset V} {D H : Finset (Finset V)} {i u v : V}
    {M : Finset (Sym2 V)}

/-- Select a sink for an assignment taken from a fixed matching. -/
theorem select_matching (hM : IsEdgeMatching G M) (hA : A.Nonempty)
    (hd : ∀ L ∈ D, Disjoint A L) (hN : ∀ L ∈ D, neighborhood G L ⊆ A)
    (p : ↥A → ↥D) (hi : Function.Injective p)
    (hp : ∀ a, ∃ w ∈ (p a).val, s(a.val,w) ∈ M) :
    ∃ F ⊆ A, ∃ H ⊆ D, F.Nonempty ∧ (∀ L ∈ H, neighborhood G L ⊆ F) ∧
      (∃ e : ↥F ≃ ↥H, ∀ a, ∃ w ∈ (e a).val, s(a.val,w) ∈ M) ∧
      Exchanges (neighborhood G) F H := by
  refine select hA hN p hi ?_ (P := fun a L => ∃ w ∈ L, s(a,w) ∈ M) hp
  intro a
  obtain ⟨w,hw,he⟩ := hp a
  exact mem_neighborhood.mpr ⟨disjoint_left.mp (hd _ (p a).property) a.property,
    w,hw,G.mem_edgeFinset.mp (hM.1 he)⟩

/-- Apply the assignment count to the barrier obtained by isolating i. -/
theorem barrier_family (hi : i ∉ gallaiD G) :
    ∃ A C D F H M, Barrier G i A C D ∧ IsMaxEdgeMatching G M ∧ F ⊆ A ∧
      F.Nonempty ∧ H ⊆ D ∧ (∀ L ∈ H, neighborhood G L ⊆ F) ∧
      (∃ e : ↥F ≃ ↥H, ∀ a, ∃ w ∈ (e a).val, s(a.val,w) ∈ M) ∧
      Exchanges (neighborhood G) F H := by
  have hb := barrier_of_nonexposable hi
  obtain ⟨P,hP⟩ := exists_isMaxEdgeMatching G
  have apply_barrier {A C D} (h : Barrier G i A C D) :
      ∃ F ⊆ A, ∃ H ⊆ D, F.Nonempty ∧ (∀ L ∈ H, neighborhood G L ⊆ F) ∧
        (∃ e : ↥F ≃ ↥H, ∀ a, ∃ w ∈ (e a).val, s(a.val,w) ∈ P) ∧
        Exchanges (neighborhood G) F H := by
    have hd (L) (hL : L ∈ D) : Disjoint A L :=
      h.ad.mono_right (fun _ hw => mem_biUnion.mpr ⟨L,hL,hw⟩)
    obtain ⟨p,hp,he⟩ := separator_assignment hP.1 h.pairwise hd h.odd h.exits
      (by rw [hP.2]; exact h.count)
    exact select_matching hP.1 ⟨i,h.mem⟩ hd (fun _ hL => h.neighbors_subset hL) p hp he
  obtain ⟨F,hF,H,hH,hne,hN,he,hx⟩ := apply_barrier hb
  exact ⟨_,_,_,F,H,P,hb,hP,hF,hne,hH,hN,he,hx⟩

/-- Extract the disjoint factor-critical family needed for matching
inside the sink, independently of the rest of the barrier. -/
theorem barrier_components (hb : Barrier G i A C D) (hF : F ⊆ A) (hH : H ⊆ D) :
    (H : Set (Finset V)).PairwiseDisjoint id ∧ Disjoint F (H.biUnion id) ∧
      ∀ L ∈ H, IsFactorCritical (G.induce (L : Set V)) := by
  refine ⟨fun _ h _ h' hne => hb.pairwise (hH h) (hH h') hne,
    hb.ad.mono hF ?_,?_⟩
  · intro x hx
    obtain ⟨L,hL,hxL⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨L,hH hL,hxL⟩
  · intro L hL
    obtain ⟨k,hk⟩ := hb.odd L (hH hL)
    exact (factorCritical_induce_iff G L).mpr ⟨card_pos.mp (by omega),hb.critical L (hH hL)⟩

/-- The exchange family of a connected graph which fails the
factor-criticality test. -/
theorem exchange_family (conn : G.Connected) (hn : ¬ IsFactorCritical G) :
    ∃ (F : Finset V) (H : Finset (Finset V)), F.Nonempty ∧
      (H : Set (Finset V)).PairwiseDisjoint id ∧ Disjoint F (H.biUnion id) ∧
      (∀ L ∈ H, IsFactorCritical (G.induce (L : Set V))) ∧
      (∀ L ∈ H, neighborhood G L ⊆ F) ∧
      (∃ g : ↥F ≃ ↥H, ∀ a, a.val ∈ neighborhood G (g a).val) ∧
      ∀ u ∈ F, ∀ K ∈ H, ∃ g : ↥(F.erase u) ≃ ↥(H.erase K),
        ∀ a, a.val ∈ neighborhood G (g a).val := by
  obtain ⟨i,hi⟩ := Gallai.exists_nonexposable G conn hn
  obtain ⟨A,C,D,F,H,M,hb,hM,hF,hne,hH,hN,⟨g,hg⟩,hx⟩ := barrier_family hi
  obtain ⟨hp,hd,hfc⟩ := barrier_components hb hF hH
  refine ⟨F,H,hne,hp,hd,hfc,hN,⟨g,?_⟩,hx⟩
  intro a
  obtain ⟨v,hv,he⟩ := hg a
  exact mem_neighborhood.mpr ⟨fun ha => disjoint_left.mp hd a.property
    (mem_biUnion.mpr ⟨_,(g a).property,ha⟩),v,hv,G.mem_edgeFinset.mp (hM.1.1 he)⟩

/-- Match every vertex of the selected family except one prescribed
separator vertex and one prescribed component vertex. -/
theorem inside (hp : (H : Set (Finset V)).PairwiseDisjoint id)
    (hd : Disjoint F (H.biUnion id))
    (hfc : ∀ L ∈ H, IsFactorCritical (G.induce (L : Set V)))
    (hx : Exchanges (neighborhood G) F H) (hu : u ∈ F) (hK : K ∈ H) (hv : v ∈ K) :
    ∃ P, IsEdgeMatching G P ∧ matchedFinset P = (F ∪ H.biUnion id) \ {u,v} := by
  have hl (L) (hL : L ∈ H) := (factorCritical_induce_iff G L).mp (hfc L hL)
  have he : H.erase K ⊆ H := erase_subset _ _
  have hp' : (↑(H.erase K) : Set (Finset V)).PairwiseDisjoint id :=
    fun _ h _ h' hne => hp (he h) (he h') hne
  have hdis : Disjoint K ((H.erase K).biUnion id) := by
    apply disjoint_left.mpr
    intro w hw hw'
    obtain ⟨L,hL,hwL⟩ := mem_biUnion.mp hw'
    exact disjoint_left.mp (hp hK (he hL) (Ne.symm (mem_erase.mp hL).1)) hw hwL
  have parts : H.biUnion id = K ∪ (H.erase K).biUnion id := by
    conv => lhs; rw [← insert_erase hK,biUnion_insert,id_eq]
  rw [parts] at hd
  obtain ⟨hfk,hfd⟩ := disjoint_union_right.mp hd
  obtain ⟨g,hg⟩ := hx u hu K hK
  have heq : (F.erase u).card = (H.erase K).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr g
  have adj (a : ↥(F.erase u)) : ∃ w ∈ (g a).val, G.Adj a.val w :=
    (mem_neighborhood.mp (hg a)).2
  choose x hmem hadj using adj
  obtain ⟨P,hP,_,hcover⟩ := assemble_perfect hp'
    (hfk.mono (erase_subset u F) (erase_subset v K)) (hfd.mono_left (erase_subset _ _))
    (hdis.mono_left (erase_subset _ _)) (fun L hL => (hl L (he hL)).1)
    (fun L hL => (hl L (he hL)).2) ((hl K hK).2 v hv) heq g g.injective x hmem hadj
  refine ⟨P,hP,?_⟩
  rw [hcover,parts]
  have huk := disjoint_left.mp hfk hu
  have hud := disjoint_left.mp hfd hu
  have hvf := disjoint_right.mp hfk hv
  have hvd := disjoint_left.mp hdis hv
  clear * - huk hud hvf hvd
  ext w
  simp only [mem_union,mem_erase,mem_sdiff,mem_insert,mem_singleton]
  grind

/-- Restore a prescribed edge in W and keep the original matching
outside W. All vertices covered before the replacement remain covered. -/
theorem replace_inside (hM : IsMaxEdgeMatching G M)
    (hclosed : ∀ x ∈ W, ∀ y, s(x,y) ∈ M → y ∈ W)
    (hu : u ∈ W) (hv : v ∈ W) (hadj : G.Adj u v)
    (hinside : ∃ P, IsEdgeMatching G P ∧ matchedFinset P = W \ {u,v}) :
    Allowed G u v := by
  obtain ⟨P,hP,hpin⟩ := hinside
  obtain ⟨Q,hQ,hout⟩ := restrict_complement hM.1 hclosed
  have hi := (add_prescribed hadj hP (by rw [hpin]; simp) (by rw [hpin]; simp)).1
  have hcov : matchedFinset (insert s(u,v) P) = W := by
    have hs : matchedFinset ({s(u,v)} : Finset (Sym2 V)) = {u,v} := by
      ext x
      simp [matchedFinset,Sym2.mem_iff]
    rw [← singleton_union,covered_union,hs,hpin]
    exact union_sdiff_of_subset (insert_subset hu (singleton_subset_iff.mpr hv))
  have hd : Disjoint (matchedFinset (insert s(u,v) P)) (matchedFinset Q) := by
    rw [hcov,hout]
    exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hm := matching_union hi hQ hd
  refine ⟨_,⟨hm,le_antisymm (matching_card_le_max G hm) ?_⟩,
    mem_union_left _ (mem_insert_self _ _)⟩
  have hsub : matchedFinset M ⊆ matchedFinset (insert s(u,v) P ∪ Q) := by
    rw [covered_union,hcov,hout]
    intro x hx
    by_cases hw : x ∈ W
    · exact mem_union_left _ hw
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hw⟩)
  have hc := card_le_card hsub
  rw [matchedFinset_card_eq_two_mul hM.1,matchedFinset_card_eq_two_mul hm,hM.2] at hc
  omega

/-- The allowed-edge lemma with the balanced family of Section 3.
No connectedness assumption is needed for the matching argument. -/
theorem allowed_edges_of_nonexposable (hi : i ∉ gallaiD G) :
    ∃ A C D F H, Barrier G i A C D ∧ F ⊆ A ∧ F.Nonempty ∧ H ⊆ D ∧
      (∀ L ∈ H, neighborhood G L ⊆ F) ∧ F.card = H.card ∧
      ∀ L ∈ H, ∀ v ∈ L, ∀ u ∉ L, G.Adj u v → Allowed G u v := by
  obtain ⟨A,C,D,F,H,M,hb,hM,hF,hne,hH,hN,⟨g,hg⟩,hx⟩ := barrier_family hi
  obtain ⟨hp,hd,hfc⟩ := barrier_components hb hF hH
  have hclosed := confined_closed hM.1 g hg (fun L hL x hx y hxy hy =>
    hN L hL (mem_neighborhood.mpr ⟨hy,x,hx,hxy.symm⟩))
  refine ⟨A,C,D,F,H,hb,hF,hne,hH,hN,?_,?_⟩
  · simpa only [Fintype.card_coe] using Fintype.card_congr g
  · intro L hL v hv u hu hadj
    have huF := hN L hL (mem_neighborhood.mpr ⟨hu,v,hv,hadj⟩)
    exact replace_inside hM hclosed (mem_union_left _ huF)
      (mem_union_right _ (mem_biUnion.mpr ⟨L,hL,hv⟩)) hadj
      (inside hp hd hfc hx huF hL hv)

/-- The connected-graph formulation used for the ear payment. -/
theorem allowed_edges (_conn : G.Connected) (hi : i ∉ gallaiD G) :
    ∃ A C D F H, Barrier G i A C D ∧ F ⊆ A ∧ F.Nonempty ∧ H ⊆ D ∧
      (∀ L ∈ H, neighborhood G L ⊆ F) ∧ F.card = H.card ∧
      ∀ L ∈ H, ∀ v ∈ L, ∀ u ∉ L, G.Adj u v → Allowed G u v :=
  allowed_edges_of_nonexposable hi

end MAP.RevExchange
