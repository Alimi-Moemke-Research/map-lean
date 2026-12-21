/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedRecursion

/-!
# Choosing five colors along two chains of bridge cuts

A row records the labels covering one bridge. A row is special if it
has only two labels. The hypotheses below isolate the properties of
the order of the links needed in the coloring argument.
-/

@[expose] public section
namespace MAP.Weighted.Coloring
open Finset

abbrev Palette := Finset (Fin 8)

variable {A E : Type} [DecidableEq E]

structure System (A E : Type) [DecidableEq E] where
  row : A → Finset E
  rank : E → ℕ
  arm : E → A → Bool
  enough : ∀ a, 2 ≤ (row a).card
  nested : ∀ (e : E) (D : Finset E), (∀ f ∈ D, rank f ≤ rank e) →
    ∀ a b, e ∈ row a → e ∈ row b → arm e a = arm e b →
    row a ∩ D ⊆ row b ∩ D ∨ row b ∩ D ⊆ row a ∩ D
  unique : ∀ e a b, (row a).card = 2 → (row b).card = 2 →
    e ∈ row a → e ∈ row b → arm e a = arm e b → a = b
  matching : ∀ a b c e f, (row a).card = 2 → (row b).card = 2 → (row c).card = 2 →
    a ≠ b → a ≠ c → e ∈ row a → e ∈ row b → f ∈ row a → f ∈ row c → e = f

variable (H : System A E) (D : Finset E) (C : E → Palette)

def hits (a : A) := H.row a ∩ D

def missing (a : A) : Palette :=
  univ.filter (fun k => ∀ f ∈ hits H D a, k ∉ C f)

def Special (a : A) : Prop := (H.row a).card = 2

def On (e : E) (i : Bool) (a : A) : Prop := e ∈ H.row a ∧ H.arm e a = i

/-- After zero, one, two, or at least three hits the number missing is
eight, three, at most one, or zero. A special row is complete after two.
Neighboring special rows awaiting their common link must retain a
common missing color when both have been hit once. -/
structure Good : Prop where
  colors : ∀ e ∈ D, (C e).card = 5
  one : ∀ a, (hits H D a).card = 1 → (missing H D C a).card = 3
  two : ∀ a, (hits H D a).card = 2 → (missing H D C a).card ≤ 1
  three : ∀ a, 3 ≤ (hits H D a).card → missing H D C a = ∅
  done : ∀ a, Special H a → (hits H D a).card = 2 → missing H D C a = ∅
  overlap : ∀ a b e, Special H a → Special H b → a ≠ b →
    e ∈ H.row a → e ∈ H.row b → e ∉ D →
    (hits H D a).card = 1 → (hits H D b).card = 1 →
    (missing H D C a ∩ missing H D C b).Nonempty

variable {H D C} {a b : A} {e : E} {i : Bool} {K B : Palette}

@[simp] theorem mem_missing {k : Fin 8} :
    k ∈ missing H D C a ↔ ∀ f ∈ hits H D a, k ∉ C f := by simp [missing]

theorem missing_zero (h : (hits H D a).card = 0) : missing H D C a = univ := by
  simp [missing,card_eq_zero.mp h]

private theorem arm_subset (hr : ∀ f ∈ D, H.rank f ≤ H.rank e)
    (ha : On H e i a) (hb : On H e i b)
    (hle : (hits H D a).card ≤ (hits H D b).card) :
    missing H D C b ⊆ missing H D C a := by
  have hsub : hits H D a ⊆ hits H D b := by
    rcases H.nested e D hr a b ha.1 hb.1 (ha.2.trans hb.2.symm) with h | h
    · exact h
    · exact (eq_of_subset_of_card_le h hle).symm.subset
  intro k hk
  exact mem_missing.mpr (fun f hf => mem_missing.mp hk f (hsub hf))

theorem arm_equal (hr : ∀ f ∈ D, H.rank f ≤ H.rank e)
    (ha : On H e i a) (hb : On H e i b)
    (heq : (hits H D a).card = (hits H D b).card) :
    missing H D C a = missing H D C b :=
  Subset.antisymm (arm_subset hr hb ha heq.ge) (arm_subset hr ha hb heq.le)

structure Forced (H : System A E) (D : Finset E) (C : E → Palette)
    (e : E) (i : Bool) (K : Palette) : Prop where
  card : K.card ≤ 1
  two : ∀ a, On H e i a → (hits H D a).card = 2 → missing H D C a ⊆ K
  one : ∀ a, On H e i a → (hits H D a).card = 1 → K ⊆ missing H D C a

theorem Good.forced (h : Good H D C) (hr : ∀ f ∈ D, H.rank f ≤ H.rank e) (i : Bool) :
    ∃ K, Forced H D C e i K := by
  by_cases hex : ∃ a, On H e i a ∧ (hits H D a).card = 2
  · obtain ⟨a,ha,ha'⟩ := hex
    refine ⟨missing H D C a,h.two a ha',?_,?_⟩
    · intro b hb h2
      exact arm_subset hr ha hb (by omega)
    · intro b hb h1
      exact arm_subset hr hb ha (by omega)
  · refine ⟨∅,by simp,?_,fun _ _ _ => empty_subset _⟩
    exact fun a ha h2 => (hex ⟨a,ha,h2⟩).elim

/-- A request for an omission arises at the first hit on a special row
whose neighbor has already received a hit. -/
structure Request (H : System A E) (D : Finset E) (e : E) (a b : A) : Prop where
  left : Special H a
  right : Special H b
  ne : a ≠ b
  touch : e ∈ H.row a
  fresh : (hits H D a).card = 0
  prior : (hits H D b).card = 1
  joint : ∃ f, f ∈ H.row a ∧ f ∈ H.row b ∧ f ≠ e

/-- The matching hypothesis implies that no other special row is touched
by the link that must omit a color. -/
theorem Request.only (h : Request H D e a b) {c : A} (hc : Special H c)
    (he : e ∈ H.row c) : a = c := by
  by_contra hn
  obtain ⟨f,hf,hb,hne⟩ := h.joint
  exact hne (H.matching a b c f e h.left h.right hc h.ne hn hf hb h.touch he)

private theorem Request.unique (h : Request H D e a b) {c d : A}
    (h' : Request H D e c d) : b = d := by
  obtain rfl := h.only h'.left h'.touch
  obtain ⟨f,hf,hb,_⟩ := h.joint
  obtain ⟨g,hg,hd,_⟩ := h'.joint
  obtain rfl := H.matching a b d f g h.left h.right h'.right h.ne h'.ne hf hb hg hd
  have h1 : H.arm f a ≠ H.arm f b :=
    fun he => h.ne (H.unique f a b h.left h.right hf hb he)
  have h2 : H.arm f a ≠ H.arm f d :=
    fun he => h'.ne (H.unique f a d h'.left h'.right hf hd he)
  apply H.unique f b d h.right h'.right hb hd
  cases ha : H.arm f a <;> cases hb : H.arm f b <;> cases hd : H.arm f d <;> simp_all

structure Omit (H : System A E) (D : Finset E) (C : E → Palette)
    (e : E) (B : Palette) : Prop where
  card : B.card ≤ 1
  full : ∀ a, Special H a → e ∈ H.row a → (hits H D a).card = 1 → B = ∅
  reserve : ∀ a b, Request H D e a b → (B ∩ missing H D C b).Nonempty

theorem Good.omit_color (h : Good H D C) {K₀ K₁ : Palette}
    (h₀ : Forced H D C e false K₀) (h₁ : Forced H D C e true K₁) :
    ∃ B, Omit H D C e B ∧ Disjoint K₀ B ∧ Disjoint K₁ B := by
  by_cases hex : ∃ a b, Request H D e a b
  · obtain ⟨a,b,hr⟩ := hex
    have hsub : ¬ missing H D C b ⊆ K₀ ∪ K₁ := by
      intro hs
      have hcard := (card_le_card hs).trans (card_union_le K₀ K₁)
      have := h.one b hr.prior
      have := h₀.card
      have := h₁.card
      omega
    obtain ⟨k,hk,hout⟩ := not_subset.mp hsub
    rw [mem_union,not_or] at hout
    refine ⟨{k},⟨by simp,?_,?_⟩,by simp [hout.1],by simp [hout.2]⟩
    · intro c hc he h1
      rw [← hr.only hc he,hr.fresh] at h1
      contradiction
    · intro c d hcd
      rw [← hr.unique hcd]
      exact ⟨k,mem_inter.mpr ⟨mem_singleton_self _,hk⟩⟩
  · refine ⟨∅,⟨by simp,fun _ _ _ _ => rfl,?_⟩,by simp,by simp⟩
    exact fun a b ha => (hex ⟨a,b,ha⟩).elim

end MAP.Weighted.Coloring
