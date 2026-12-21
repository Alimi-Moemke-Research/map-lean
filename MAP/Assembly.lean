/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Structure

/-! # Reassembling matchings across a separator

All edge matchings live on the same vertex type. The prescribed edges
leave the separator and hit distinct factor-critical components. Choosing
one exposed vertex in every component makes the internal and prescribed
matchings vertex-disjoint.
-/

@[expose] public section
namespace MAP.Matching

open Finset
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem covered_union (M N : Finset (Sym2 V)) :
    matchedFinset (M ∪ N) = matchedFinset M ∪ matchedFinset N := by
  ext v
  simp only [matchedFinset, mem_filter, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨e, he | he, hv⟩
    · exact .inl ⟨e, he, hv⟩
    · exact .inr ⟨e, he, hv⟩
  · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
    · exact ⟨e, .inl he, hv⟩
    · exact ⟨e, .inr he, hv⟩

/-- Two matchings whose covered vertex sets are disjoint can be combined. -/
theorem matching_union {M N : Finset (Sym2 V)}
    (hm : IsEdgeMatching G M) (hn : IsEdgeMatching G N)
    (hd : Disjoint (matchedFinset M) (matchedFinset N)) : IsEdgeMatching G (M ∪ N) := by
  refine ⟨union_subset hm.1 hn.1, ?_⟩
  intro e he e' he' hne v hv
  rcases mem_union.mp he with he | he <;> rcases mem_union.mp he' with he' | he'
  · exact hm.2 e he e' he' hne v hv
  · exact disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ _, e, he, hv.1⟩)
      (mem_filter.mpr ⟨mem_univ _, e', he', hv.2⟩)
  · exact disjoint_left.mp hd (mem_filter.mpr ⟨mem_univ _, e', he', hv.2⟩)
      (mem_filter.mpr ⟨mem_univ _, e, he, hv.1⟩)
  · exact hn.2 e he e' he' hne v hv

variable {A C : Finset V} {D : Finset (Finset V)}

/-- In each member of a disjoint family, leave one vertex exposed.
Any set explicitly avoided in every local matching remains exposed. -/
theorem merge_components {B : Finset V}
    (hp : (↑D : Set (Finset V)).PairwiseDisjoint id)
    (hmatch : ∀ K ∈ D, ∃ M, IsEdgeMatching G M ∧ matchedFinset M ⊆ K ∧
      (matchedFinset M).card + 1 = K.card ∧ Disjoint (matchedFinset M) B) :
    ∃ M, IsEdgeMatching G M ∧ matchedFinset M ⊆ D.biUnion id ∧
      (matchedFinset M).card + D.card = (D.biUnion id).card ∧
      Disjoint (matchedFinset M) B := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨∅, ⟨empty_subset _, fun e he => (notMem_empty e he).elim⟩, ?_⟩
    simp [matchedFinset]
  | @insert K D hk ih =>
    obtain ⟨M, hm, hmk, hcount, hmb⟩ := hmatch K (mem_insert_self _ _)
    have hsub : (↑D : Set (Finset V)) ⊆ ↑(insert K D : Finset (Finset V)) :=
      fun _ h => mem_insert_of_mem h
    obtain ⟨N, hn, hnd, hsize, hnb⟩ := ih (fun _ hu _ hv hne => hp (hsub hu) (hsub hv) hne)
      (fun L hL => hmatch L (mem_insert_of_mem hL))
    have hkd : Disjoint K (D.biUnion id) := by
      rw [disjoint_left]
      intro v hv h
      obtain ⟨L, hL, hvL⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (hp (mem_insert_self K D) (mem_insert_of_mem hL)
        (fun h => hk (h.symm ▸ hL))) hv hvL
    have hmn := hkd.mono hmk hnd
    refine ⟨M ∪ N, matching_union hm hn hmn, ?_⟩
    rw [covered_union, biUnion_insert, id_eq, card_union_of_disjoint hmn,
      card_insert_of_notMem hk, card_union_of_disjoint hkd]
    exact ⟨union_subset_union hmk hnd, by omega, disjoint_union_left.mpr ⟨hmb,hnb⟩⟩

/-- Pair each vertex of a separator with a distinct vertex outside it. -/
theorem attachment_matching (x : ↥A → V) (hxi : Function.Injective x)
    (hxa : ∀ a, x a ∉ A) (ha : ∀ a, G.Adj a.val (x a)) :
    ∃ M, IsEdgeMatching G M ∧ (∀ a, s(a.val, x a) ∈ M) ∧
      matchedFinset M = A ∪ univ.image x := by
  let M := univ.image fun a : ↥A => s(a.val, x a)
  have he (a : ↥A) : s(a.val, x a) ∈ M := mem_image.mpr ⟨a, mem_univ _, rfl⟩
  refine ⟨M, ⟨?_, ?_⟩, he, ?_⟩
  · intro e h
    obtain ⟨a, _, rfl⟩ := mem_image.mp h
    exact G.mem_edgeFinset.mpr (ha a)
  · intro e he e' he' hne v
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    obtain ⟨b, _, rfl⟩ := mem_image.mp he'
    rintro ⟨h, h'⟩
    have hab : a ≠ b := fun h => hne (h ▸ rfl)
    rcases Sym2.mem_iff.mp h with rfl | rfl <;> rcases Sym2.mem_iff.mp h' with h' | h'
    · exact hab (Subtype.ext h')
    · exact hxa b (h' ▸ a.property)
    · exact hxa a (h'.symm ▸ b.property)
    · exact hab (hxi h')
  · ext v
    constructor
    · intro h
      obtain ⟨_, e, hmem, hv⟩ := mem_filter.mp h
      obtain ⟨a, _, rfl⟩ := mem_image.mp hmem
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact mem_union.mpr (.inl a.property)
      · exact mem_union.mpr (.inr (mem_image.mpr ⟨a, mem_univ _, rfl⟩))
    · intro h
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp h with ha | hx
      · exact ⟨_, he ⟨v, ha⟩, Sym2.mem_mk_left _ _⟩
      · obtain ⟨a, _, rfl⟩ := mem_image.mp hx
        exact ⟨_, he a, Sym2.mem_mk_right _ _⟩

/-- An assignment into distinct components allows us to reserve the
designated endpoints when we choose the component matchings. -/
theorem reserve_endpoints
    (hp : (↑D : Set (Finset V)).PairwiseDisjoint id)
    (hne : ∀ K ∈ D, K.Nonempty)
    (hfc : ∀ K ∈ D, ∀ v ∈ K, ∃ M, IsEdgeMatching G M ∧ matchedFinset M = K.erase v)
    (f : ↥A → ↥D) (hi : Function.Injective f)
    (x : ↥A → V) (hx : ∀ a, x a ∈ (f a).val) :
    ∃ M, IsEdgeMatching G M ∧ matchedFinset M ⊆ D.biUnion id ∧
      (matchedFinset M).card + D.card = (D.biUnion id).card ∧
      Disjoint (matchedFinset M) (univ.image x) := by
  apply merge_components hp
  intro K hK
  have hex : ∃ v ∈ K, ∀ a, x a ∈ K → x a = v := by
    have hf (a : ↥A) (h : x a ∈ K) : f a = ⟨K,hK⟩ := by
      apply Subtype.ext
      by_contra hne'
      exact disjoint_left.mp (hp (f a).property hK hne') (hx a) h
    by_cases h : ∃ a, x a ∈ K
    · obtain ⟨a, ha⟩ := h
      exact ⟨x a, ha, fun b hb => congrArg x (hi ((hf b hb).trans (hf a ha).symm))⟩
    · obtain ⟨v, hv⟩ := hne K hK
      exact ⟨v, hv, fun b hb => (h ⟨b, hb⟩).elim⟩
  obtain ⟨v, hv, hchoice⟩ := hex
  obtain ⟨M, hm, he⟩ := hfc K hK v hv
  refine ⟨M, hm, ?_⟩
  rw [he]
  refine ⟨erase_subset _ _, card_erase_add_one hv, disjoint_left.mpr ?_⟩
  intro w hw h
  obtain ⟨a, _, rfl⟩ := mem_image.mp h
  exact (mem_erase.mp hw).1 (hchoice a (mem_erase.mp hw).2)

/-- Reassemble a matching from prescribed edges from A, one internal
matching per component of D, and a perfect matching of C. The deficiency
inside the union is the number of unassigned components. -/
theorem assemble
    (hp : (↑D : Set (Finset V)).PairwiseDisjoint id)
    (hac : Disjoint A C) (had : Disjoint A (D.biUnion id)) (hcd : Disjoint C (D.biUnion id))
    (hne : ∀ K ∈ D, K.Nonempty)
    (hfc : ∀ K ∈ D, ∀ v ∈ K, ∃ M, IsEdgeMatching G M ∧ matchedFinset M = K.erase v)
    (hc : ∃ M, IsEdgeMatching G M ∧ matchedFinset M = C)
    (f : ↥A → ↥D) (hi : Function.Injective f)
    (x : ↥A → V) (hx : ∀ a, x a ∈ (f a).val) (ha : ∀ a, G.Adj a.val (x a)) :
    ∃ M, IsEdgeMatching G M ∧ (∀ a, s(a.val, x a) ∈ M) ∧
      matchedFinset M ⊆ A ∪ C ∪ D.biUnion id ∧
      2 * M.card + D.card = (A ∪ C ∪ D.biUnion id).card + A.card := by
  have hxD : univ.image x ⊆ D.biUnion id := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨_, (f a).property, hx a⟩
  have hxi : Function.Injective x := by
    intro a b hab
    apply hi
    apply Subtype.ext
    by_contra hn
    exact disjoint_left.mp (hp (f a).property (f b).property hn) (hx a) (hab.symm ▸ hx b)
  have hax := had.mono_right hxD
  have hxa (a : ↥A) : x a ∉ A :=
    disjoint_right.mp hax (mem_image.mpr ⟨a, mem_univ _, rfl⟩)
  obtain ⟨M, hm, hall, hmV⟩ := attachment_matching x hxi hxa ha
  obtain ⟨N, hn, hnD, hcount, hnX⟩ := reserve_endpoints hp hne hfc f hi x hx
  obtain ⟨L, hl, hlV⟩ := hc
  have hmn : Disjoint (matchedFinset M) (matchedFinset N) := by
    rw [hmV]
    exact disjoint_union_left.mpr ⟨had.mono_right hnD, hnX.symm⟩
  have hmnl : Disjoint (matchedFinset (M ∪ N)) (matchedFinset L) := by
    rw [hlV, covered_union, hmV]
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hac, (hcd.mono_right hxD).symm⟩,
      (hcd.mono_right hnD).symm⟩
  have hu := matching_union (matching_union hm hn hmn) hl hmnl
  refine ⟨_, hu, fun a => mem_union_left _ (mem_union_left _ (hall a)), ?_, ?_⟩
  · rw [covered_union, covered_union, hmV, hlV]
    exact union_subset (union_subset (union_subset
      (subset_union_left.trans subset_union_left) (hxD.trans subset_union_right))
      (hnD.trans subset_union_right)) (subset_union_right.trans subset_union_left)
  · rw [← matchedFinset_card_eq_two_mul hu, covered_union,
      card_union_of_disjoint hmnl, covered_union, card_union_of_disjoint hmn,
      hmV, hlV, card_union_of_disjoint hax, card_image_of_injective _ hxi,
      card_univ, Fintype.card_coe, card_union_of_disjoint (disjoint_union_left.mpr ⟨had,hcd⟩),
      card_union_of_disjoint hac]
    omega

/-- If the separator count is tight, every such reassembly is maximum. -/
theorem assemble_max
    (hp : (↑D : Set (Finset V)).PairwiseDisjoint id)
    (hac : Disjoint A C) (had : Disjoint A (D.biUnion id)) (hcd : Disjoint C (D.biUnion id))
    (hne : ∀ K ∈ D, K.Nonempty)
    (hfc : ∀ K ∈ D, ∀ v ∈ K, ∃ M, IsEdgeMatching G M ∧ matchedFinset M = K.erase v)
    (hc : ∃ M, IsEdgeMatching G M ∧ matchedFinset M = C)
    (hcover : A ∪ C ∪ D.biUnion id = univ)
    (hcount : 2 * maxMatchingSize G + D.card = Fintype.card V + A.card)
    (f : ↥A → ↥D) (hi : Function.Injective f)
    (x : ↥A → V) (hx : ∀ a, x a ∈ (f a).val) (ha : ∀ a, G.Adj a.val (x a)) :
    ∃ M, IsMaxEdgeMatching G M ∧ ∀ a, s(a.val, x a) ∈ M := by
  obtain ⟨M, hm, hall, _, hsize⟩ := assemble hp hac had hcd hne hfc hc f hi x hx ha
  rw [hcover, card_univ] at hsize
  exact ⟨M, ⟨hm, by omega⟩, hall⟩

/-- If every component is assigned a separator vertex, the reassembled
matching covers the union exactly. This also applies to a proper subset
of the ambient vertex type, as in the two deletion cases of Section 5. -/
theorem assemble_perfect
    (hp : (↑D : Set (Finset V)).PairwiseDisjoint id)
    (hac : Disjoint A C) (had : Disjoint A (D.biUnion id)) (hcd : Disjoint C (D.biUnion id))
    (hne : ∀ K ∈ D, K.Nonempty)
    (hfc : ∀ K ∈ D, ∀ v ∈ K, ∃ M, IsEdgeMatching G M ∧ matchedFinset M = K.erase v)
    (hc : ∃ M, IsEdgeMatching G M ∧ matchedFinset M = C)
    (heq : A.card = D.card)
    (f : ↥A → ↥D) (hi : Function.Injective f)
    (x : ↥A → V) (hx : ∀ a, x a ∈ (f a).val) (ha : ∀ a, G.Adj a.val (x a)) :
    ∃ M, IsEdgeMatching G M ∧ (∀ a, s(a.val, x a) ∈ M) ∧
      matchedFinset M = A ∪ C ∪ D.biUnion id := by
  obtain ⟨M, hm, hall, hsub, hsize⟩ := assemble hp hac had hcd hne hfc hc f hi x hx ha
  rw [← matchedFinset_card_eq_two_mul hm] at hsize
  exact ⟨M, hm, hall, eq_of_subset_of_card_le hsub (by omega)⟩

end MAP.Matching
