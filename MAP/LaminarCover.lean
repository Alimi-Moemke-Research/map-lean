/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LaminarCount

/-!
# Hitting boundaries in a laminar family

Mark a minimal remaining shore. Among its ancestors whose boundaries
meet its own, take the largest and choose a label common to the two
boundaries. Delete all shores hit by that label and repeat. Along any
inclusion chain the marked shores have disjoint boundaries.
-/

@[expose] public section
namespace MAP.Laminar

open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E]
    {L : Finset (Finset V)} {B : Finset V → Finset E}

variable (hl : IsLaminar L) (hne : ∀ S ∈ L, S.Nonempty) (hb : ∀ S ∈ L, (B S).Nonempty)
    (hint : ∀ A ∈ L, ∀ S ∈ L, ∀ T ∈ L, A ⊆ S → S ⊆ T → B A ∩ B T ⊆ B S)

include hl hne hb hint in
/-- One label of A hits every ancestor that can be hit from A. -/
theorem farthest_label {A : Finset V} (ha : A ∈ L) :
    ∃ e ∈ B A, ∀ S ∈ L, A ⊆ S → (B A ∩ B S).Nonempty → e ∈ B S := by
  let D := L.filter fun S => A ⊆ S ∧ (B A ∩ B S).Nonempty
  have hd : D.Nonempty := ⟨A,mem_filter.mpr ⟨ha,Subset.rfl,by simpa using hb A ha⟩⟩
  obtain ⟨T,ht,hm⟩ := exists_max_image D Finset.card hd
  obtain ⟨ht,hat,e,he⟩ := mem_filter.mp ht
  refine ⟨e,(mem_inter.mp he).1,?_⟩
  intro S hs has hi
  refine hint A ha S hs T ht has ?_ he
  rcases hl S hs T ht with h | h | h
  · obtain ⟨v,hv⟩ := hne A ha
    exact (disjoint_left.mp h (has hv) (hat hv)).elim
  · exact h
  · exact (eq_of_subset_of_card_le h (hm S (mem_filter.mpr ⟨hs,has,hi⟩))).symm.subset

include hl hne hb hint in
/-- One distinct label per marked shore suffices. No label can hit
two comparable marked shores, even if they are far apart in the family. -/
theorem mark_cover_chains :
    ∃ M ⊆ L, ∃ P : Finset E, P.card = M.card ∧
      (∀ S ∈ L, (P ∩ B S).Nonempty) ∧ (∀ e ∈ P, ∃ S ∈ L, e ∈ B S) ∧
      ∀ S ∈ M, ∀ T ∈ M, T ⊂ S → Disjoint (B S) (B T) := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases hL : L.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp hL]
      exact ⟨∅,Subset.rfl,∅,by simp⟩
    obtain ⟨A,ha,hmin⟩ := exists_min_image L Finset.card hL
    obtain ⟨e,he,hmax⟩ := farthest_label hl hne hb hint ha
    let K := L.filter fun S => e ∉ B S
    have hk : K ⊂ L := ⟨filter_subset _ _,fun h => (mem_filter.mp (h ha)).2 he⟩
    obtain ⟨M,hm,P,hcard,hcover,hmem,hsep⟩ :=
      ih K hk (hl.mono hk.1) (fun S h => hne S (hk.1 h)) (fun S h => hb S (hk.1 h))
        (fun A h S h' T h'' => hint A (hk.1 h) S (hk.1 h') T (hk.1 h''))
    have ham : A ∉ M := fun h => (mem_filter.mp (hm h)).2 he
    have hep : e ∉ P := by
      intro hp
      obtain ⟨S,hs,hh⟩ := hmem e hp
      exact (mem_filter.mp hs).2 hh
    refine ⟨insert A M,insert_subset ha (hm.trans hk.1),insert e P,?_,?_,?_,?_⟩
    · rw [card_insert_of_notMem ham,card_insert_of_notMem hep,hcard]
    · intro S hs
      by_cases h : e ∈ B S
      · exact ⟨e,mem_inter.mpr ⟨mem_insert_self ..,h⟩⟩
      exact (hcover S (mem_filter.mpr ⟨hs,h⟩)).mono
        (inter_subset_inter_right (subset_insert _ _))
    · intro f hf
      rcases mem_insert.mp hf with rfl | hf
      · exact ⟨A,ha,he⟩
      obtain ⟨S,hs,hh⟩ := hmem f hf
      exact ⟨S,hk.1 hs,hh⟩
    · intro S hs' T ht' hts
      rcases mem_insert.mp hs' with rfl | hs
      · have htL := insert_subset ha (hm.trans hk.1) ht'
        exact ((card_lt_card hts).not_ge (hmin T htL)).elim
      rcases mem_insert.mp ht' with rfl | ht
      · obtain ⟨hsL,hn⟩ := mem_filter.mp (hm hs)
        exact disjoint_left.mpr fun f hf hg => hn (hmax S hsL hts.1 ⟨f,mem_inter.mpr ⟨hg,hf⟩⟩)
      exact hsep S hs T ht hts

include hl hne hb hint in
/-- Each child in the marked family has boundary disjoint from that
of its parent. The empty family requires no labels. -/
theorem mark_cover :
    ∃ M ⊆ L, ∃ P : Finset E, P.card ≤ M.card ∧
      (∀ S ∈ L, (P ∩ B S).Nonempty) ∧ (∀ e ∈ P, ∃ S ∈ L, e ∈ B S) ∧
      ∀ S ∈ M, ∀ T ∈ children M S, Disjoint (B S) (B T) := by
  obtain ⟨M,hm,P,hcard,hcover,hmem,hsep⟩ := mark_cover_chains hl hne hb hint
  exact ⟨M,hm,P,hcard.le,hcover,hmem,fun S hs T ht =>
    hsep S hs T (children_subset M S ht) (child_ssubset ht)⟩

end MAP.Laminar
