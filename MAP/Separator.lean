/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Hall

/-!
# Finding the minimal separator set of Section 3

The test asks whether the current set contains a nonempty qualifying subset.
It is monotone. Hence a failed attempt to erase a vertex remains a failure
when other vertices are erased. One pass in any fixed order suffices.
-/

@[expose] public section

namespace MAP.Separator
open Finset

variable {A D : Type*} [DecidableEq A]

/-- Does B contain some nonempty S with at least |S| confined components? -/
def Contains (family : Finset D) (N : D → Finset A) (B : Finset A) : Prop :=
  ∃ S ⊆ B, S.Nonempty ∧ S.card ≤ (confined family N S).card

/-- Can the components confined to B be assigned distinct neighbours after erasing b? -/
def Saturates (family : Finset D) (N : D → Finset A) (B : Finset A) (b : A) : Prop :=
  ∃ f : ↥(confined family N B) → A, Function.Injective f ∧
    ∀ d, f d ∈ (N d.val).erase b

variable {family : Finset D} {N : D → Finset A} {B : Finset A}

theorem Contains.mono (h : Contains family N B) {U : Finset A} (hBU : B ⊆ U) :
    Contains family N U := by
  obtain ⟨S,hS,hne,hcard⟩ := h
  exact ⟨S, hS.trans hBU, hne, hcard⟩

/-- A sufficient condition for the initial set to pass the test. -/
theorem contains_of_card (hne : B.Nonempty) (hsize : B.card ≤ family.card)
    (hsub : ∀ d ∈ family, N d ⊆ B) : Contains family N B := by
  refine ⟨B, Subset.rfl, hne, ?_⟩
  rwa [confined, filter_eq_self.mpr hsub]

variable [DecidableEq D]

/-- A qualifying subset is detected by deleting one of its members.
Conversely a Hall-deficient family after one deletion gives a qualifying
subset by taking its original neighbourhood. -/
theorem contains_iff_failure (hne : ∀ d ∈ family, (N d).Nonempty) :
    Contains family N B ↔ ∃ b ∈ B, ¬ Saturates family N B b := by
  constructor
  · rintro ⟨S,hS,⟨b,hb⟩,hcard⟩
    refine ⟨b, hS hb, ?_⟩
    rintro ⟨f,hf,hmem⟩
    let j : ↥(confined family N S) → ↥(confined family N B) := fun d =>
      ⟨d.val, mem_filter.mpr ⟨(mem_filter.mp d.property).1,
        (mem_filter.mp d.property).2.trans hS⟩⟩
    let g : ↥(confined family N S) → ↥(S.erase b) := fun d =>
      ⟨f (j d), erase_subset_erase b (mem_filter.mp d.property).2 (hmem (j d))⟩
    have hj : Function.Injective j := by
      intro d e h
      apply Subtype.ext
      exact congrArg (fun x : ↥(confined family N B) => x.val) h
    have hg : Function.Injective g := fun _ _ he => hj (hf (congrArg Subtype.val he))
    have hbound := card_le_card_of_injective hg
    have hdrop := card_erase_add_one hb
    omega
  · rintro ⟨b,_,hfail⟩
    let t : ↥(confined family N B) → Finset A := fun d => (N d.val).erase b
    obtain ⟨s,hdef⟩ := not_forall.mp
      (mt (all_card_le_biUnion_card_iff_existsInjective' t).mp hfail)
    let T := s.biUnion fun d => N d.val
    have hT : T ⊆ B := by
      intro a ha
      obtain ⟨d,_,hd⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp d.property).2 hd
    have hneT : T.Nonempty := by
      obtain ⟨d,hd⟩ := card_pos.mp (show 0 < s.card by omega)
      obtain ⟨a,ha⟩ := hne d.val (mem_filter.mp d.property).1
      exact ⟨a, mem_biUnion.mpr ⟨d,hd,ha⟩⟩
    have hs : s.image Subtype.val ⊆ confined family N T := by
      intro y hy
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨(mem_filter.mp d.property).1, fun _ ha =>
        mem_biUnion.mpr ⟨d,hd,ha⟩⟩
    have hsub : T ⊆ insert b (s.biUnion t) := by
      intro a ha
      obtain ⟨d,hd,had⟩ := mem_biUnion.mp ha
      by_cases h : a = b
      · exact mem_insert.mpr (.inl h)
      · exact mem_insert.mpr (.inr (mem_biUnion.mpr ⟨d, hd, mem_erase.mpr ⟨h,had⟩⟩))
    have hbound := (card_le_card hsub).trans (card_insert_le _ _)
    have hcount := card_le_card hs
    rw [card_image_of_injective _ Subtype.val_injective] at hcount
    exact ⟨T, hT, hneT, by omega⟩


omit [DecidableEq D] in
/-- Once every individual deletion fails the containment test, the
surviving set itself must qualify and has no smaller qualifying subset. -/
theorem Contains.minimal (h : Contains family N B)
    (hstop : ∀ b ∈ B, ¬ Contains family N (B.erase b)) : Minimal family N B := by
  have hsmall : ∀ S : Finset A, S.Nonempty → S ⊂ B → (confined family N S).card < S.card := by
    intro S hne hS
    obtain ⟨b,hb,hbS⟩ := (ssubset_iff_of_subset hS.1).mp hS
    exact Nat.not_le.mp fun hle =>
      hstop b hb ⟨S, subset_erase.mpr ⟨hS.1, hbS⟩, hne, hle⟩
  obtain ⟨S,hS,hne,hcard⟩ := h
  have hBS : B ⊆ S := by
    by_contra hn
    exact (hsmall S hne ⟨hS, hn⟩).not_ge hcard
  have he := Subset.antisymm hS hBS
  subst S
  exact ⟨hne, hcard, hsmall⟩

/-- Try each deletion once, in the specified order. -/
def prune (test : Finset A → Bool) : List A → Finset A → Finset A
  | [], B => B
  | b :: rest, B => prune test rest (if test (B.erase b) then B.erase b else B)

omit [DecidableEq D] in
/-- Each deletion trial either succeeds or proves that the vertex must
survive in any qualifying subset of the remaining vertices. -/
theorem prune_spec {test : Finset A → Bool}
    (htest : ∀ S ⊆ B, test S = true ↔ Contains family N S)
    (h : Contains family N B) (order : List A) :
    let F := prune test order B
    F ⊆ B ∧ Contains family N F ∧ ∀ b ∈ order, b ∈ F → ¬ Contains family N (F.erase b) := by
  induction order generalizing B with
  | nil => exact ⟨Subset.rfl, h, by simp⟩
  | cons a rest ih =>
    let C := if test (B.erase a) then B.erase a else B
    have hc : C ⊆ B ∧ Contains family N C ∧ (a ∈ C → ¬ Contains family N (C.erase a)) := by
      unfold C
      split
      · next hy =>
        exact ⟨erase_subset _ _, (htest _ (erase_subset _ _)).mp hy, fun ha => (notMem_erase _ _ ha).elim⟩
      · next hn =>
        exact ⟨Subset.rfl, h, fun _ hc => hn ((htest _ (erase_subset _ _)).mpr hc)⟩
    obtain ⟨hsub,hpass,hstop⟩ :=
      ih (fun S hS => htest S (hS.trans hc.1)) hc.2.1
    refine ⟨hsub.trans hc.1, hpass, fun b hb hmem => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact fun he => hc.2.2 (hsub hmem) (he.mono (erase_subset_erase _ hsub))
    · exact hstop b hb hmem

omit [DecidableEq D] in
theorem prune_minimal {test : Finset A → Bool}
    (htest : ∀ S ⊆ B, test S = true ↔ Contains family N S)
    (h : Contains family N B) {order : List A} (horder : ∀ b ∈ B, b ∈ order) :
    prune test order B ⊆ B ∧ Minimal family N (prune test order B) := by
  obtain ⟨hs,hp,hstop⟩ := prune_spec htest h order
  exact ⟨hs, hp.minimal fun b hb => hstop b (horder b (hs hb)) hb⟩

omit [DecidableEq D] in
/-- The nonempty qualifying set of Section 3, before the graph is encoded. -/
theorem exists_minimal (hne : B.Nonempty) (hsize : B.card ≤ family.card)
    (hsub : ∀ d ∈ family, N d ⊆ B) : ∃ F ⊆ B, Minimal family N F := by
  classical
  let test : Finset A → Bool := fun S => decide (Contains family N S)
  have ht : ∀ S ⊆ B, test S = true ↔ Contains family N S := fun _ _ => decide_eq_true_iff
  exact ⟨_, prune_minimal ht (contains_of_card hne hsize hsub) (order := B.toList)
    (fun _ hb => mem_toList.mpr hb)⟩

/-- Test the possible deletions in the bipartite graph. -/
def containsTest (saturate : Finset A → A → Bool) (order : List A) (B : Finset A) : Bool :=
  order.any fun b => decide (b ∈ B) && !saturate B b

/-- Single pass over the separator. Each iteration calls one containment
test, which scans the same list of possible deletions. -/
def search (saturate : Finset A → A → Bool) (order : List A) (B : Finset A) : Finset A :=
  prune (containsTest saturate order) order B

theorem containsTest_spec (hne : ∀ d ∈ family, (N d).Nonempty)
    {saturate : Finset A → A → Bool}
    (hsat : ∀ b ∈ B, saturate B b = true ↔ Saturates family N B b)
    {order : List A} (horder : ∀ b ∈ B, b ∈ order) :
    containsTest saturate order B = true ↔ Contains family N B := by
  rw [contains_iff_failure hne]
  simp only [containsTest, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · rintro ⟨b,_,hb,hfail⟩
    exact ⟨b, hb, mt (hsat b hb).mpr hfail⟩
  · rintro ⟨b,hb,hfail⟩
    exact ⟨b, horder b hb, hb, mt (hsat b hb).mp hfail⟩

/-- Correctness for any implementation of the bipartite saturation query,
using only subsets of the original separator and vertices of the tested subset. -/
theorem search_spec (hB : B.Nonempty) (hsize : B.card ≤ family.card)
    (hsub : ∀ d ∈ family, N d ⊆ B) (hne : ∀ d ∈ family, (N d).Nonempty)
    {saturate : Finset A → A → Bool}
    (hsat : ∀ S ⊆ B, ∀ b ∈ S, saturate S b = true ↔ Saturates family N S b)
    {order : List A} (horder : ∀ b ∈ B, b ∈ order) :
    search saturate order B ⊆ B ∧ Minimal family N (search saturate order B) :=
  prune_minimal (fun S hS => containsTest_spec hne (hsat S hS) (fun b hb => horder b (hS hb)))
    (contains_of_card hB hsize hsub) horder

end MAP.Separator
