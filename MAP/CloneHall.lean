/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Hall

/-!
# Assigning the expanded separator after deletions

The projection of the surviving separator representatives misses at most
one original vertex, whether we delete one representative or two twins.
This observation lets the two cases of Section 5 share one Hall proof.
-/

@[expose] public section
namespace MAP.Separator
open Finset

variable {A D U : Type*} [DecidableEq A] [DecidableEq D] [DecidableEq U]
    {family R : Finset D} {N : D → Finset A} {F : Finset A}
    {S T : Finset U} {π : U → A}

/-- Restriction cannot increase the number of repeated representatives. -/
theorem projection_excess_le (π : U → A) (h : T ⊆ S) :
    T.card + (S.image π).card ≤ (T.image π).card + S.card := by
  have heq : S.image π = (S \ T).image π ∪ T.image π := by
    rw [← image_union, sdiff_union_of_subset h]
  have hcard := card_union_le ((S \ T).image π) (T.image π)
  rw [← heq] at hcard
  have h₁ : ((S \ T).image π).card ≤ (S \ T).card := card_image_le
  have h₂ := card_sdiff_add_card_eq_card h
  omega

/-- The Hall argument for any surviving set S of representatives and
family R of surviving components. A test set whose projection is all of
F sees every surviving component. A proper projection has one unit of
surplus, which covers the possible missing vertex of F. -/
theorem Minimal.assign_projection (h : Minimal family N F)
    (hr : R ⊆ confined family N F) (hne : ∀ d ∈ R, (N d).Nonempty)
    (hproj : S.image π ⊆ F) (hcard : S.card = R.card)
    (hmiss : F.card ≤ (S.image π).card + 1) :
    ∃ f : ↥S ≃ ↥R, ∀ u, π u.val ∈ N (f u).val := by
  let H := confined family N F
  have hall (T : Finset U) (ht : T ⊆ S) :
      T.card ≤ ((T.image π).biUnion (neighbours R N)).card := by
    rcases T.eq_empty_or_nonempty with h0 | hT
    · simp [h0]
    have hsub : T.image π ⊆ F := (image_mono π ht).trans hproj
    by_cases hfull : F ⊆ T.image π
    · have hR : R ⊆ (T.image π).biUnion (neighbours R N) := by
        intro d hd
        obtain ⟨a, ha⟩ := hne d hd
        exact mem_biUnion.mpr ⟨a, hfull ((mem_filter.mp (hr hd)).2 ha),
          mem_filter.mpr ⟨hd,ha⟩⟩
      exact (card_le_card ht).trans (hcard.le.trans (card_le_card hR))
    have hmore := h.surplus (hT.image π) ⟨hsub,hfull⟩
    have hbound : (T.image π).biUnion (neighbours H N) ⊆
        (T.image π).biUnion (neighbours R N) ∪ (H \ R) := by
      intro d hd
      obtain ⟨a,ha,had⟩ := mem_biUnion.mp hd
      obtain ⟨hH,had'⟩ := mem_filter.mp had
      by_cases hR : d ∈ R
      · exact mem_union_left _ (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨hR,had'⟩⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hH,hR⟩)
    have hle := (card_le_card hbound).trans (card_union_le _ _)
    have hremain := card_sdiff_add_card_eq_card hr
    have hexcess := projection_excess_le π ht
    dsimp only [H] at hle
    omega
  let t (u : ↥S) := neighbours R N (π u.val)
  have hall' (s : Finset ↥S) : s.card ≤ (s.biUnion t).card := by
    have hs : s.image Subtype.val ⊆ S := image_subset_iff.mpr fun u _ => u.property
    have h' := hall _ hs
    rw [card_image_of_injective _ Subtype.val_injective, image_biUnion, image_biUnion] at h'
    exact h'
  obtain ⟨g,hg,hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall'
  let j : ↥S → ↥R := fun u => ⟨g u,(mem_filter.mp (hmem u)).1⟩
  have hi : Function.Injective j := fun _ _ he => hg (congrArg Subtype.val he)
  have hb : Function.Bijective j := (Fintype.bijective_iff_injective_and_card j).mpr
    ⟨hi, by simpa only [Fintype.card_coe] using hcard⟩
  exact ⟨Equiv.ofBijective j hb, fun u => (mem_filter.mp (hmem u)).2⟩

/-- Deletion on the expanded separator. Every remaining representative
can be assigned a distinct component, and every component is assigned. -/
theorem Minimal.assign_delete_one (h : Minimal family N F)
    (hne : ∀ d ∈ confined family N F, (N d).Nonempty)
    (hproj : S.image π = F) (hcard : S.card = (confined family N F).card + 1)
    {u : U} (hu : u ∈ S) :
    ∃ f : ↥(S.erase u) ≃ ↥(confined family N F), ∀ a, π a.val ∈ N (f a).val := by
  have he : F = insert (π u) ((S.erase u).image π) := by
    rw [← image_insert, insert_erase hu, hproj]
  have hm := card_insert_le (π u) ((S.erase u).image π)
  rw [← he] at hm
  have hc := card_erase_add_one hu
  exact h.assign_projection (Subset.refl _) hne
    ((image_mono π (erase_subset _ _)).trans hproj.le) (by omega) hm

/-- Deletion in a component d. Match two distinct twins u and v to each
other, then assign the remaining representatives to all components but d. -/
theorem Minimal.assign_delete_twins (h : Minimal family N F)
    (hne : ∀ d ∈ confined family N F, (N d).Nonempty)
    (hproj : S.image π = F) (hcard : S.card = (confined family N F).card + 1)
    {d : D} (hd : d ∈ confined family N F)
    {u v : U} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v) (heq : π u = π v) :
    ∃ f : ↥((S.erase u).erase v) ≃ ↥((confined family N F).erase d),
      ∀ a, π a.val ∈ N (f a).val := by
  have hv' := mem_erase.mpr ⟨huv.symm,hv⟩
  have he : F = insert (π u) (((S.erase u).erase v).image π) := by
    calc
      F = (insert u (insert v ((S.erase u).erase v))).image π := by
        rw [insert_erase hv', insert_erase hu, hproj]
      _ = _ := by rw [image_insert, image_insert, heq, insert_idem]
  have hm := card_insert_le (π u) (((S.erase u).erase v).image π)
  rw [← he] at hm
  have hc := card_erase_add_one hu
  have hc' := card_erase_add_one hv'
  have hd' := card_erase_add_one hd
  have hs : (S.erase u).erase v ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  exact h.assign_projection (erase_subset _ _) (fun e he => hne e (mem_erase.mp he).2)
    ((image_mono π hs).trans hproj.le) (by omega) hm

omit [DecidableEq D] [DecidableEq U] in
/-- The extra separator representative ensures that twins exist. The
argument permits copies to be distributed among different vertices. -/
theorem Minimal.twins_exist (h : Minimal family N F) (hproj : S.image π = F)
    (hcard : S.card = (confined family N F).card + 1) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ π u = π v := by
  apply exists_ne_map_eq_of_card_image_lt
  rw [hproj, hcard]
  exact Nat.lt_succ_of_le h.large

omit [DecidableEq D] [DecidableEq U] in
/-- The specific multiplicities in Section 5 imply the surjectivity
used in both deletion lemmas. Every vertex other than b has at most
one representative, and b has at most p+2 representatives in total. -/
theorem Minimal.projection_of_fibres (h : Minimal family N F)
    (hproj : S.image π ⊆ F) (hcard : S.card = (confined family N F).card + 1)
    (b : A) (hi : Set.InjOn π ↑(S.filter fun a => π a ≠ b))
    (hmult : (S.filter fun a => π a = b).card ≤ (confined family N F).card - F.card + 2) :
    S.image π = F := by
  apply eq_of_subset_of_card_le hproj
  have hsize := h.large
  have hsum := card_filter_add_card_filter_not (s := S) (fun u => π u = b)
  by_cases hb : b ∈ S.image π
  · have hs : (S.filter fun a => π a ≠ b).image π ⊆ (S.image π).erase b := by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      exact mem_erase.mpr ⟨(mem_filter.mp hu).2, mem_image.mpr ⟨u,(mem_filter.mp hu).1,rfl⟩⟩
    have hc := card_le_card hs
    rw [card_image_of_injOn hi] at hc
    have hdrop := card_erase_add_one hb
    simp only [ne_eq] at hc
    omega
  · have hinj : Set.InjOn π ↑S := by
      apply hi.mono
      intro u hu
      exact mem_filter.mpr ⟨hu, fun he => hb (mem_image.mpr ⟨u,hu,he⟩)⟩
    rw [card_image_of_injOn hinj]
    omega

end MAP.Separator
