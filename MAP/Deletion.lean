/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Induced

/-!
# Deletion tests for exposability and allowed edges

Isolating a vertex preserves identifiers in all subsequent matching queries.
Component counts must account for the isolated vertices separately.
-/

@[expose] public section
namespace MAP.Matching
open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} {S : Finset V} {u v : V}

/-- Keep precisely the edges with both endpoints in S. -/
def keep (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    DecidableRel (keep G S).Adj := fun a b =>
  inferInstanceAs (Decidable (G.Adj a b ∧ a ∈ S ∧ b ∈ S))

theorem matching_keep_iff :
    IsEdgeMatching (keep G S) M ↔ IsEdgeMatching G M ∧ matchedFinset M ⊆ S := by
  constructor
  · intro h
    refine ⟨⟨?_, h.2⟩, ?_⟩
    · rintro ⟨x,y⟩ he
      exact G.mem_edgeFinset.mpr (((keep G S).mem_edgeFinset.mp (h.1 he)).1)
    · intro a ha
      obtain ⟨_,e,he,hv⟩ := mem_filter.mp ha
      obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact ((keep G S).mem_edgeFinset.mp (h.1 he)).2.1
  · rintro ⟨h,hs⟩
    refine ⟨?_,h.2⟩
    rintro ⟨x,y⟩ he
    exact (keep G S).mem_edgeFinset.mpr ⟨G.mem_edgeFinset.mp (h.1 he),
      hs (mem_filter.mpr ⟨mem_univ _,_,he,Sym2.mem_mk_left _ _⟩),
      hs (mem_filter.mpr ⟨mem_univ _,_,he,Sym2.mem_mk_right _ _⟩)⟩

theorem max_keep_iff : IsMaxEdgeMatching (keep G S) M ↔ MaxOn G S M := by
  constructor
  · rintro ⟨hm,hc⟩
    obtain ⟨hg,hs⟩ := matching_keep_iff.mp hm
    refine ⟨hg,hs,fun C hg' hs' => ?_⟩
    rw [hc]
    exact matching_card_le_max (keep G S) (matching_keep_iff.mpr ⟨hg',hs'⟩)
  · rintro ⟨hg,hs,h⟩
    have hm := (matching_keep_iff (G := G) (S := S)).mpr ⟨hg,hs⟩
    obtain ⟨N,hn,hc⟩ := exists_isMaxEdgeMatching (keep G S)
    obtain ⟨hg',hs'⟩ := matching_keep_iff.mp hn
    exact ⟨hm,le_antisymm (matching_card_le_max _ hm) (hc ▸ h N hg' hs')⟩

theorem mem_gallaiD_iff_keep (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    v ∈ gallaiD G ↔ maxMatchingSize (keep G (univ.erase v)) = maxMatchingSize G := by
  rw [mem_gallaiD_iff]
  obtain ⟨N,hn,hc⟩ := exists_isMaxEdgeMatching (keep G (univ.erase v))
  obtain ⟨hg,hs⟩ := matching_keep_iff.mp hn
  rw [← hc]
  constructor
  · rintro ⟨M,⟨hm,hm'⟩,hv⟩
    refine le_antisymm (matching_card_le_max G hg) ?_
    rw [← hm']
    exact (max_keep_iff.mp ⟨hn,hc⟩).2.2 M hm fun x hx =>
      mem_erase.mpr ⟨fun h => hv (h ▸ hx),mem_univ _⟩
  · exact fun h => ⟨N,⟨hg,h⟩,fun hv => (mem_erase.mp (hs hv)).1 rfl⟩

/-- Deleting a nonexposable vertex costs exactly one edge. -/
theorem nonexposable_count (hv : v ∉ gallaiD G) :
    maxMatchingSize (keep G (univ.erase v)) + 1 = maxMatchingSize G := by
  obtain ⟨N,hn,hc⟩ := exists_isMaxEdgeMatching (keep G (univ.erase v))
  have h := max_keep_iff.mp ⟨hn,hc⟩
  have hle := matching_card_le_max G h.1
  obtain ⟨M,hm,hM⟩ := exists_isMaxEdgeMatching G
  have hbound := h.2.2 (M \ lost M {v}) (edgeMatching_subset hm sdiff_subset) (by
    intro x hx
    obtain ⟨_,e,hed,hxe⟩ := mem_filter.mp hx
    obtain ⟨he,hnot⟩ := mem_sdiff.mp hed
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact hnot (mem_filter.mpr ⟨he,_,mem_singleton_self _,hxe⟩))
  have hsmall := lost_le hm {v}
  rw [card_singleton] at hsmall
  have hsum : (M \ lost M {v}).card + (lost M {v}).card = M.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hne := mt (mem_gallaiD_iff_keep G v).mpr hv
  omega

/-- A maximum matching of the graph uses this particular edge. -/
def Allowed (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Prop :=
  ∃ M, IsMaxEdgeMatching G M ∧ s(u,v) ∈ M

theorem add_prescribed (h : G.Adj u v) (hm : IsEdgeMatching G M)
    (hu : u ∉ matchedFinset M) (hv : v ∉ matchedFinset M) :
    IsEdgeMatching G (insert s(u,v) M) ∧ (insert s(u,v) M).card = M.card + 1 := by
  have noMeet : ∀ e ∈ M, ∀ x : V, x ∈ s(u,v) → x ∉ e := by
    intro e he x hx he'
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hu (mem_filter.mpr ⟨mem_univ _,_,he,he'⟩)
    · exact hv (mem_filter.mpr ⟨mem_univ _,_,he,he'⟩)
  refine ⟨⟨insert_subset (G.mem_edgeFinset.mpr h) hm.1, ?_⟩,
    card_insert_of_notMem fun he => noMeet _ he _ (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)⟩
  intro e he f hf hne x hx
  rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
  · exact hne rfl
  · exact noMeet _ hf x hx.1 hx.2
  · exact noMeet _ he x hx.2 hx.1
  · exact hm.2 _ he _ hf hne x hx

theorem allowed_iff_keep (h : G.Adj u v) :
    Allowed G u v ↔ maxMatchingSize (keep G (univ \ {u,v})) + 1 = maxMatchingSize G := by
  obtain ⟨N,hn,hc⟩ := exists_isMaxEdgeMatching (keep G (univ \ {u,v}))
  have hN := max_keep_iff.mp ⟨hn,hc⟩
  have hmiss : ∀ x ∈ ({u,v} : Finset V), x ∉ matchedFinset N :=
    fun _ hx hnx => (mem_sdiff.mp (hN.2.1 hnx)).2 hx
  obtain ⟨hi,hsize⟩ := add_prescribed h hN.1 (hmiss u (by simp)) (hmiss v (by simp))
  rw [← hc, ← hsize]
  refine ⟨?_,fun h' => ⟨_,⟨hi,h'⟩,mem_insert_self _ _⟩⟩
  rintro ⟨M,⟨hm,hM⟩,he⟩
  refine le_antisymm (matching_card_le_max G hi) ?_
  have hsub : matchedFinset (M.erase s(u,v)) ⊆ univ \ {u,v} := by
    intro x hx
    obtain ⟨_,e,hed,hxe⟩ := mem_filter.mp hx
    obtain ⟨hne,he'⟩ := mem_erase.mp hed
    refine mem_sdiff.mpr ⟨mem_univ _,fun hv => hm.2 _ he' _ he hne x ⟨hxe,?_⟩⟩
    simpa [Sym2.mem_iff] using hv
  have hle := hN.2.2 _ (edgeMatching_subset hm (erase_subset _ _)) hsub
  have := card_erase_add_one he
  omega

end MAP.Matching
