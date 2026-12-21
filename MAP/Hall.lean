/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Combinatorics.Hall.Finite

/-!
# Minimal separators and prescribed components

The left vertices are of type A. An index of type D names one component and
N gives its external neighbours. The family of components need not be all
the components of a graph. This is the finite incidence argument in Section 3.
-/

@[expose] public section

namespace MAP.Separator
open Finset

variable {A D : Type*} [DecidableEq A] [DecidableEq D]

/-- Components whose entire external neighbourhood lies in F. -/
def confined (family : Finset D) (N : D → Finset A) (F : Finset A) : Finset D :=
  family.filter fun d => N d ⊆ F

/-- Components of H adjacent to a given separator vertex. -/
def neighbours (H : Finset D) (N : D → Finset A) (a : A) : Finset D :=
  H.filter fun d => a ∈ N d

/-- Minimality among nonempty sets. The empty set is never tested. -/
structure Minimal (family : Finset D) (N : D → Finset A) (F : Finset A) : Prop where
  nonempty : F.Nonempty
  large : F.card ≤ (confined family N F).card
  smaller : ∀ S : Finset A, S.Nonempty → S ⊂ F → (confined family N S).card < S.card

variable {family : Finset D} {N : D → Finset A} {F : Finset A}

theorem neighbours_eq_sdiff (family : Finset D) (N : D → Finset A) (F T : Finset A) :
    T.biUnion (neighbours (confined family N F) N) =
      confined family N F \ confined family N (F \ T) := by
  ext d
  simp only [mem_biUnion, neighbours, confined, mem_sdiff, mem_filter]
  constructor
  · rintro ⟨a, ha, hd, had⟩
    exact ⟨hd, fun h => (mem_sdiff.mp (h.2 had)).2 ha⟩
  · rintro ⟨hd, h⟩
    by_contra ht
    apply h
    refine ⟨hd.1, fun a ha => mem_sdiff.mpr ⟨hd.2 ha, fun hat => ?_⟩⟩
    exact ht ⟨a, hat, hd, ha⟩

/-- The extra unit in the Hall bound of Section 3. -/
theorem Minimal.surplus (h : Minimal family N F) {T : Finset A}
    (hne : T.Nonempty) (hlt : T ⊂ F) :
    T.card + ((confined family N F).card - F.card) + 1 ≤
      (T.biUnion (neighbours (confined family N F) N)).card := by
  have ht := card_lt_card hlt
  have hd := card_sdiff_add_card_eq_card hlt.1
  have hp := card_pos.mpr hne
  have hsub : F \ T ⊂ F := ssubset_iff_of_subset sdiff_subset |>.mpr (by
    obtain ⟨a, ha⟩ := hne
    exact ⟨a, hlt.1 ha, fun hx => (mem_sdiff.mp hx).2 ha⟩)
  have hc := h.smaller (F \ T) (card_pos.mp (by omega)) hsub
  have hsize := h.large
  rw [neighbours_eq_sdiff]
  have hlow := le_card_sdiff (confined family N (F \ T)) (confined family N F)
  omega

/-- After reserving any vertex b of F and any component d, all the other
vertices of F can be assigned distinct adjacent components avoiding d.
The reserved pair need not be adjacent. -/
theorem Minimal.assign_avoiding (h : Minimal family N F) {b : A} (hb : b ∈ F) (d : D) :
    ∃ f : ↥(F.erase b) → D, Function.Injective f ∧
      ∀ a, f a ∈ confined family N F ∧ a.val ∈ N (f a) ∧ f a ≠ d := by
  let H := confined family N F
  let t : ↥(F.erase b) → Finset D := fun a => (neighbours H N a.val).erase d
  have hall : ∀ s : Finset ↥(F.erase b), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with h0 | hne
    · simp [h0]
    let T := s.image Subtype.val
    have hc : T.card = s.card := card_image_of_injective _ Subtype.val_injective
    have hT : T ⊂ F := by
      constructor
      · intro a ha
        obtain ⟨x, _, rfl⟩ := mem_image.mp ha
        exact (mem_erase.mp x.property).2
      · intro hsub
        obtain ⟨x, _, hx⟩ := mem_image.mp (hsub hb)
        exact (mem_erase.mp x.property).1 hx
    have hw := h.surplus (show T.Nonempty from hne.image _) hT
    have hle : T.biUnion (neighbours H N) ⊆ insert d (s.biUnion t) := by
      intro c hmem
      obtain ⟨a, ha, had⟩ := mem_biUnion.mp hmem
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      by_cases hcd : c = d
      · exact mem_insert.mpr (.inl hcd)
      · exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨x, hx, mem_erase.mpr ⟨hcd, had⟩⟩))
    have hsize := (card_le_card hle).trans (card_insert_le _ _)
    change (T.biUnion (neighbours (confined family N F) N)).card ≤ _ at hsize
    omega
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨f, hf, fun a => ?_⟩
  obtain ⟨hne, ha⟩ := mem_erase.mp (hmem a)
  exact ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2, hne⟩

end MAP.Separator
