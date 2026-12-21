/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedArms

/-!
# Meeting all prescriptions on a link

Each arm requires at most two colors, except when it completes a special
row. Two full triples fit because of the overlap invariant. The optional
omitted color can always be avoided.
-/

@[expose] public section
namespace MAP.Weighted.Coloring
open Finset

variable {A E : Type} [DecidableEq E] {H : System A E} {D : Finset E}
    {C : E → Palette} {e : E} {i : Bool} {K B : Palette}

structure Plan (H : System A E) (D : Finset E) (C : E → Palette)
    (e : E) (i : Bool) (B P : Palette) : Prop where
  size : P.card ≤ 2 ∨ ∃ a, On H e i a ∧ Special H a ∧
    (hits H D a).card = 1 ∧ P = missing H D C a
  avoids : Disjoint P B
  forced : ∀ a, On H e i a → (hits H D a).card = 2 → missing H D C a ⊆ P
  ordinary : ∀ a, On H e i a → (hits H D a).card = 1 → (missing H D C a \ P).card ≤ 1
  special : ∀ a, On H e i a → Special H a → (hits H D a).card = 1 → missing H D C a ⊆ P

private theorem Good.plan (h : Good H D C) (hr : ∀ f ∈ D, H.rank f ≤ H.rank e)
    (hk : Forced H D C e i K) (ho : Omit H D C e B) (hd : Disjoint K B) :
    ∃ P, Plan H D C e i B P := by
  by_cases hex : ∃ a, On H e i a ∧ Special H a ∧ (hits H D a).card = 1
  · obtain ⟨a,ha,hs,h1⟩ := hex
    refine ⟨missing H D C a,.inr ⟨a,ha,hs,h1,rfl⟩,?_,?_,?_,?_⟩
    · simp [ho.full a hs ha.1 h1]
    · exact fun b hb h2 => (hk.two b hb h2).trans (hk.one a ha h1)
    · intro b hb h1'
      simp [arm_equal hr hb ha (h1'.trans h1.symm) (C := C)]
    · intro b hb _ h1'
      exact (arm_equal hr hb ha (h1'.trans h1.symm)).subset
  by_cases ho1 : ∃ a, On H e i a ∧ (hits H D a).card = 1
  · obtain ⟨a,ha,h1⟩ := ho1
    have hsub := subset_sdiff.mpr ⟨hk.one a ha h1,hd⟩
    have hsize : 2 ≤ (missing H D C a \ B).card := by
      have := card_sdiff_add_card_inter (missing H D C a) B
      have := card_le_card (inter_subset_right (s₁ := missing H D C a) (s₂ := B))
      have := h.one a h1
      have := ho.card
      omega
    obtain ⟨P,hk',hp,hc⟩ := exists_subsuperset_card_eq hsub (hk.card.trans (by decide)) hsize
    obtain ⟨hp',hd'⟩ := subset_sdiff.mp hp
    refine ⟨P,.inl hc.le,hd',fun b hb h2 => (hk.two b hb h2).trans hk',?_,?_⟩
    · intro b hb h1'
      rw [arm_equal hr hb ha (h1'.trans h1.symm),card_sdiff,
        inter_eq_left.mpr hp',hc,h.one a h1]
    · exact fun b hb hs h1' => (hex ⟨b,hb,hs,h1'⟩).elim
  · refine ⟨K,.inl (hk.card.trans (by decide)),hd,hk.two,?_,?_⟩
    · exact fun b hb h1 => (ho1 ⟨b,hb,h1⟩).elim
    · exact fun b hb _ h1 => (ho1 ⟨b,hb,h1⟩).elim

private theorem Good.fits (h : Good H D C) (he : e ∉ D) {P Q : Palette}
    (hp : Plan H D C e false B P) (hq : Plan H D C e true B Q) : (P ∪ Q).card ≤ 5 := by
  have hcard := card_union_le P Q
  rcases hp.size with hp | ⟨a,ha,hs,h1,rfl⟩ <;>
      rcases hq.size with hq | ⟨b,hb,hs',h1',rfl⟩
  · omega
  · have := h.one b h1'
    omega
  · have := h.one a h1
    omega
  · have hne : a ≠ b := by
      rintro rfl
      exact Bool.false_ne_true (ha.2.symm.trans hb.2)
    have hpos := card_pos.mpr (h.overlap a b e hs hs' hne ha.1 hb.1 he h1 h1')
    have := card_union_add_card_inter (missing H D C a) (missing H D C b)
    have := h.one a h1
    have := h.one b h1'
    omega

structure Choice (H : System A E) (D : Finset E) (C : E → Palette)
    (e : E) (P : Palette) : Prop where
  card : P.card = 5
  forced : ∀ a, e ∈ H.row a → (hits H D a).card = 2 → missing H D C a ⊆ P
  ordinary : ∀ a, e ∈ H.row a → (hits H D a).card = 1 → (missing H D C a \ P).card ≤ 1
  special : ∀ a, e ∈ H.row a → Special H a → (hits H D a).card = 1 → missing H D C a ⊆ P
  reserve : ∀ a b, Request H D e a b → (missing H D C b \ P).Nonempty

theorem Good.choose (h : Good H D C) (he : e ∉ D) (hr : ∀ f ∈ D, H.rank f ≤ H.rank e) :
    ∃ R, Choice H D C e R := by
  obtain ⟨K₀,h₀⟩ := h.forced hr false
  obtain ⟨K₁,h₁⟩ := h.forced hr true
  obtain ⟨B,hB,hd₀,hd₁⟩ := h.omit_color h₀ h₁
  obtain ⟨P,hp⟩ := h.plan hr h₀ hB hd₀
  obtain ⟨Q,hq⟩ := h.plan hr h₁ hB hd₁
  have hsub : P ∪ Q ⊆ univ \ B :=
    subset_sdiff.mpr ⟨subset_univ _,disjoint_union_left.mpr ⟨hp.avoids,hq.avoids⟩⟩
  have hsize : 5 ≤ (univ \ B).card := by
    rw [card_sdiff,inter_univ,card_fin]
    have := hB.card
    omega
  obtain ⟨R,hr',hd,hc⟩ := exists_subsuperset_card_eq hsub (h.fits he hp hq) hsize
  have hpr : P ⊆ R := subset_union_left.trans hr'
  have hqr : Q ⊆ R := subset_union_right.trans hr'
  refine ⟨R,hc,?_,?_,?_,?_⟩
  · intro a ha h2
    cases hi : H.arm e a
    · exact (hp.forced a ⟨ha,hi⟩ h2).trans hpr
    · exact (hq.forced a ⟨ha,hi⟩ h2).trans hqr
  · intro a ha h1
    cases hi : H.arm e a
    · exact (card_le_card (sdiff_subset_sdiff_right _ hpr)).trans (hp.ordinary a ⟨ha,hi⟩ h1)
    · exact (card_le_card (sdiff_subset_sdiff_right _ hqr)).trans (hq.ordinary a ⟨ha,hi⟩ h1)
  · intro a ha hs h1
    cases hi : H.arm e a
    · exact (hp.special a ⟨ha,hi⟩ hs h1).trans hpr
    · exact (hq.special a ⟨ha,hi⟩ hs h1).trans hqr
  · intro a b hab
    obtain ⟨k,hk⟩ := hB.reserve a b hab
    obtain ⟨hk',hk''⟩ := mem_inter.mp hk
    exact ⟨k,mem_sdiff.mpr ⟨hk'',fun h => (mem_sdiff.mp (hd h)).2 hk'⟩⟩

end MAP.Weighted.Coloring
