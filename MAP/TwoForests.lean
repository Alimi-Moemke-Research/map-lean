/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
import MAP.Half
import MAP.EvenCuts
import Mathlib.Data.Finset.Max

/-!
# A feasible solution supported on two forests

Select a minimal set of labels hitting every nonempty cut, keeping
the free matching. Repeat on the remaining labels, this time without
forced edges. Each set has fewer labels than vertices. Together they
retain two labels on every cut that originally had at least two.
-/

@[expose] public section
namespace MAP.TwoForests

open Finset Cslib.Multigraph MAP.EvenCuts

variable {V F E I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

private def Forest (ends : I → Sym2 V) (T : Finset I) : Prop :=
  ∀ L ⊆ T, L.Nonempty → ∃ e ∈ L, ∃ S, e ∈ edgeCut ends S ∧
    ∀ f ∈ L, f ∈ edgeCut ends S → f = e

private def Inside (ends : I → Sym2 V) (L : Finset I) (A : Finset V) : Prop :=
  ∀ e ∈ L, ∀ u ∈ ends e, u ∈ A

/-- Split the vertex set at one edge isolated by a cut and count on
the two nonempty sides. -/
private theorem forest_size (ends : I → Sym2 V) (L : Finset I) (hL : Forest ends L)
    (A : Finset V) (ha : A.Nonempty) (hin : Inside ends L A) : L.card < A.card := by
  classical
  rcases L.eq_empty_or_nonempty with h | h
  · rw [h,card_empty]
    exact card_pos.mpr ha
  obtain ⟨e,he,S,hc,hiso⟩ := hL L (Subset.rfl) h
  obtain ⟨a,haS,b,hbS,hab⟩ := mem_edgeCut.mp hc
  have haA := hin e he a (by rw [hab]; simp)
  have hbA := hin e he b (by rw [hab]; simp)
  have hleft : (A ∩ S).Nonempty := ⟨a,mem_inter.mpr ⟨haA,haS⟩⟩
  have hright : (A \ S).Nonempty := ⟨b,mem_sdiff.mpr ⟨hbA,mem_compl.mp hbS⟩⟩
  let p (f : I) := ∀ u ∈ ends f, u ∈ S
  have hsub {T : Finset I} (ht : T ⊆ L.erase e) : Forest ends T :=
    fun U hu => hL U (hu.trans (ht.trans (erase_subset _ _)))
  have il : Inside ends ((L.erase e).filter p) (A ∩ S) := by
    intro f hf u hu
    obtain ⟨hl,hh⟩ := mem_filter.mp hf
    exact mem_inter.mpr ⟨hin f (mem_erase.mp hl).2 u hu,hh u hu⟩
  have ir : Inside ends ((L.erase e).filter fun f => ¬ p f) (A \ S) := by
    intro f hf u hu
    obtain ⟨hl,hh⟩ := mem_filter.mp hf
    obtain ⟨hne,hfL⟩ := mem_erase.mp hl
    refine mem_sdiff.mpr ⟨hin f hfL u hu,fun hus => hne (hiso f hfL ?_)⟩
    unfold p at hh
    push Not at hh
    obtain ⟨w,hw,hws⟩ := hh
    obtain ⟨i,j,hij⟩ : ∃ i j, ends f = s(i,j) := by
      obtain ⟨i,j⟩ := ends f
      exact ⟨i,j,rfl⟩
    rw [hij,Sym2.mem_iff] at hu hw
    rw [mem_cut_of_eq hij]
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> tauto
  have hl := forest_size ends _ (hsub (filter_subset _ _)) _ hleft il
  have hr := forest_size ends _ (hsub (filter_subset _ _)) _ hright ir
  have hp := card_filter_add_card_filter_not (s := L.erase e) p
  have hv := card_inter_add_card_sdiff A S
  have heq := card_erase_add_one he
  omega
termination_by L.card
decreasing_by all_goals exact (card_le_card (filter_subset _ _)).trans_lt (card_erase_lt_of_mem he)

private def Hits (ends : I → Sym2 V) (A T : Finset I) : Prop :=
  ∀ S : Finset V, (edgeCut ends S ∩ A).Nonempty → (edgeCut ends S ∩ T).Nonempty

/-- Extend a forced forest to a spanning forest of the available labels. -/
private theorem thin (ends : I → Sym2 V) (hn : 0 < Fintype.card V)
    (A D : Finset I) (hd : D ⊆ A) (hf : Forest ends D) :
    ∃ T ⊆ A, D ⊆ T ∧ Hits ends A T ∧ T.card < Fintype.card V := by
  classical
  let choices := A.powerset.filter fun T => D ⊆ T ∧ Hits ends A T
  have hn' : choices.Nonempty :=
    ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl),hd,fun _ h => h⟩⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image choices card hn'
  obtain ⟨hsub,hdT,hh⟩ := mem_filter.mp ht
  have hta := mem_powerset.mp hsub
  have htF : Forest ends T := by
    intro L hl hne
    by_cases hld : L ⊆ D
    · exact hf L hld hne
    obtain ⟨e,he,hed⟩ := not_subset.mp hld
    have hbad : ¬ Hits ends A (T.erase e) := by
      intro hx
      have hm : T.erase e ∈ choices := by
        refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hta),?_,hx⟩
        intro f hfd
        exact mem_erase.mpr ⟨fun h => hed (h ▸ hfd),hdT hfd⟩
      exact (card_erase_lt_of_mem (hl he)).not_ge (hmin _ hm)
    unfold Hits at hbad
    push Not at hbad
    obtain ⟨S,hS,hno⟩ := hbad
    have hi (f) (hft : f ∈ T) (hfc : f ∈ edgeCut ends S) : f = e := by
      by_contra h
      exact (ne_empty_iff_nonempty.mpr ⟨f,mem_inter.mpr ⟨hfc,mem_erase.mpr ⟨h,hft⟩⟩⟩) hno
    obtain ⟨f,hf⟩ := hh S hS
    obtain ⟨hfc,hft⟩ := mem_inter.mp hf
    exact ⟨e,he,S,hi f hft hfc ▸ hfc,fun f h => hi f (hl h)⟩
  refine ⟨T,hta,hdT,hh,?_⟩
  rw [← card_univ]
  exact forest_size ends T htF univ (card_pos.mp (by rw [card_univ]; exact hn))
    (fun _ _ _ _ => mem_univ _)

private theorem double_cover (ends : I → Sym2 V) (hn : 0 < Fintype.card V)
    (D : Finset I) (hf : Forest ends D) :
    ∃ T : Finset I, D ⊆ T ∧ T.card + 2 ≤ 2 * Fintype.card V ∧
      ∀ S, 2 ≤ (edgeCut ends S).card → 2 ≤ (edgeCut ends S ∩ T).card := by
  obtain ⟨A,_,ha,h₁,hca⟩ := thin ends hn univ D (subset_univ _) hf
  obtain ⟨B,hb,_,h₂,hcb⟩ := thin ends hn (univ \ A) ∅ (empty_subset _)
    (fun L hl hlne => (ne_empty_iff_nonempty.mpr hlne (subset_empty.mp hl)).elim)
  refine ⟨A ∪ B,ha.trans subset_union_left,?_,?_⟩
  · have := card_union_le A B
    omega
  intro S hs
  by_cases hx : edgeCut ends S ⊆ A
  · rw [inter_eq_left.mpr (hx.trans subset_union_left)]
    exact hs
  obtain ⟨e,he,hne⟩ := not_subset.mp hx
  obtain ⟨f,hf⟩ := h₁ S ⟨e,mem_inter.mpr ⟨he,mem_univ _⟩⟩
  obtain ⟨g,hg⟩ := h₂ S ⟨e,mem_inter.mpr ⟨he,mem_sdiff.mpr ⟨mem_univ _,hne⟩⟩⟩
  obtain ⟨hfc,hfa⟩ := mem_inter.mp hf
  obtain ⟨hgc,hgb⟩ := mem_inter.mp hg
  have hfg : f ≠ g := fun h => (mem_sdiff.mp (hb hgb)).2 (h ▸ hfa)
  rw [← card_pair hfg]
  exact card_le_card (insert_subset (mem_inter.mpr ⟨hfc,mem_union_left _ hfa⟩)
    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hgc,mem_union_right _ hgb⟩)))

variable [Fintype F] [Fintype E] [DecidableEq E] (G : Network V F E)

omit [DecidableEq E] in
private theorem forced_forest (hm : G.FreeMatching) :
    Forest (Half.ends G) (univ.disjSum (∅ : Finset E)) := by
  intro L hl hne
  obtain ⟨f,hf⟩ := hne
  have old {e : F ⊕ E} (he : e ∈ L) : ∃ f : F, e = Sum.inl f := by
    cases e with
    | inl i => exact ⟨i,rfl⟩
    | inr i => exact (notMem_empty i (inr_mem_disjSum.mp (hl he))).elim
  obtain ⟨i,rfl⟩ := old hf
  obtain ⟨u,v,hi⟩ : ∃ u v, G.free i = s(u,v) := by
    obtain ⟨u,v⟩ := G.free i
    exact ⟨u,v,rfl⟩
  have hne : u ≠ v := by simpa [hi,Sym2.mk_isDiag_iff] using G.free_loopless i
  have hm₁ : i ∈ incidence G.free u :=
    mem_incidence.mpr ⟨by rw [hi]; simp,G.free_loopless i⟩
  refine ⟨_,hf,{u},?_,?_⟩
  · rw [Half.cut_ends,inl_mem_disjSum,mem_cut_of_eq hi]
    exact .inl ⟨mem_singleton_self _,fun h => hne (mem_singleton.mp h).symm⟩
  intro e he hc
  obtain ⟨j,rfl⟩ := old he
  rw [Half.cut_ends,inl_mem_disjSum] at hc
  obtain ⟨w,hw,t,_,hj⟩ := mem_edgeCut.mp hc
  have hm₂ : j ∈ incidence G.free u := by
    refine mem_incidence.mpr ⟨?_,G.free_loopless j⟩
    rw [hj,mem_singleton.mp hw]
    simp
  exact congrArg Sum.inl (card_le_one.mp (hm u) _ hm₂ _ hm₁)

/-- Buy at most 2n−2−|F| links in a feasible matching instance. -/
theorem two_forests (hi : G.IsInstance) :
    ∃ P, G.Feasible P ∧ P.card + Fintype.card F + 2 ≤ 2 * Fintype.card V := by
  classical
  have hn := lt_of_lt_of_le (by decide : 0 < 2) hi.1
  obtain ⟨T,ht,hcard,hcut⟩ := double_cover (Half.ends G) hn _ (forced_forest G hi.2.1)
  let P := univ.filter fun e => Sum.inr e ∈ T
  have he : T = (univ : Finset F).disjSum P := by
    ext z
    cases z with
    | inl f =>
      exact iff_of_true (ht (inl_mem_disjSum.mpr (mem_univ _)))
        (inl_mem_disjSum.mpr (mem_univ _))
    | inr e => simp [P]
  rw [he,card_disjSum,card_univ] at hcard
  refine ⟨P,?_,by omega⟩
  intro S hs
  have hc := hi.2.2 S hs
  rw [inter_univ] at hc
  have hh := hcut S (by rw [Half.cut_ends,card_disjSum]; exact hc)
  have heq : edgeCut (Half.ends G) S ∩ T =
      (edgeCut G.free S).disjSum (edgeCut G.paid S ∩ P) := by
    rw [Half.cut_ends,he]
    ext z
    cases z <;> simp
  rwa [heq,card_disjSum] at hh

end MAP.TwoForests
