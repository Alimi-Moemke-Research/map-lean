/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedBridges
public import MAP.WeightedColoring

/-!
# Ordering links directly by the rooted bridge cuts

A bridge cut is oriented away from a nonspecial root. The resulting
shores are laminar, since crossing tight cuts of threshold one would
give an integer equal to one half. Rank a link by the number of these
shores containing both ends. On either arm of a link, every earlier
link covering a smaller shore must also cover the larger shore.
-/

@[expose] public section
namespace MAP.Weighted
open Finset Cslib.Multigraph Cslib.WeightedCut MAP.EvenCuts

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E} {T : Finset E}
    {U W : Finset V} {r : V} {e f : E}

theorem Thin.compl (h : Thin G T U) : Thin G T Uᶜ :=
  ⟨nontrivial_compl h.1,by rw [cutCount_compl,h.2]⟩

omit [Fintype F] in
@[simp] theorem covers_compl : covers G T Uᶜ = covers G T U := by simp [covers,edgeCut_compl]

theorem Thin.enough (h : Thin G T U) (hs : HalfSafe G) : 2 ≤ (covers G T U).card := by
  have hc := h.2
  have hb := hs U h.1
  have := card_sdiff_add_card_inter (edgeCut G.paid U) T
  unfold cutCount at hc
  unfold covers
  omega

theorem Thin.singleton (h : Thin G T U) (hs : HalfSafe G) (hl : Leaf G)
    (hr : ¬ Special G T r) (hu : r ∉ U) (ht : (covers G T U).card = 2) :
    ∃ a, U = {a} ∧ Special G T a := by
  suffices U.card = 1 by
    obtain ⟨a,rfl⟩ := card_eq_one.mp this
    exact ⟨a,rfl,h,ht⟩
  have hc := h.2
  have hb := hs U h.1
  have := card_sdiff_add_card_inter (edgeCut G.paid U) T
  unfold cutCount at hc
  unfold covers at ht
  have hn := card_pos.mpr h.1.1
  have hn' := card_pos.mpr h.compl.1.1
  by_contra hne
  have h1 : Uᶜ.card = 1 := by
    by_contra h2
    exact hl U ⟨by omega,by omega,by omega,by omega⟩
  obtain ⟨a,ha⟩ := card_eq_one.mp h1
  have hra : r = a := mem_singleton.mp (ha ▸ mem_compl.mpr hu)
  apply hr
  rw [hra,Special,← ha]
  exact ⟨h.compl,by rw [covers_compl]; exact ht⟩

def Rooted (G : Network V F E) (T : Finset E) (r : V) (U : Finset V) : Prop :=
  Thin G T U ∧ r ∉ U

theorem Rooted.nested (hc : Connected G T) (hu : Rooted G T r U)
    (hw : Rooted G T r W) (hi : (U ∩ W).Nonempty) : U ⊆ W ∨ W ⊆ U := by
  by_contra hn
  obtain ⟨h1,h2⟩ := not_or.mp hn
  have h : Crossing U W :=
    ⟨sdiff_nonempty.mpr h1,hi,sdiff_nonempty.mpr h2,
      r,mem_compl.mpr (fun hm => (mem_union.mp hm).elim hu.2 hw.2)⟩
  have hsafe : Safe (Half.ends G) (retained T) 1 :=
    fun X hx => by rw [retained_cap]; exact hc X hx
  have hb := h.boundary hsafe ⟨hu.1.1,by rw [retained_cap,hu.1.2]⟩
    ⟨hw.1.1,by rw [retained_cap,hw.1.2]⟩
  omega

namespace Order

variable (G T r)

noncomputable def left (e : E) := (Quot.out (G.paid e)).1

noncomputable def right (e : E) := (Quot.out (G.paid e)).2

noncomputable def above (e : E) : Finset (Finset V) := by
  classical
  exact univ.filter (fun U => Rooted G T r U ∧ left G e ∈ U ∧ right G e ∈ U)

noncomputable def arm (e : E) (U : Finset V) := decide (left G e ∈ U)

variable {G T r}

@[simp] theorem mem_above :
    U ∈ above G T r e ↔ Rooted G T r U ∧ left G e ∈ U ∧ right G e ∈ U := by
  classical
  simp [above]

omit [Fintype F] [DecidableEq E] in
private theorem crosses :
    e ∈ edgeCut G.paid U ↔
      (left G e ∈ U ∧ right G e ∉ U) ∨ (right G e ∈ U ∧ left G e ∉ U) :=
  mem_cut_of_eq (show G.paid e = s(left G e,right G e) from (Quot.out_eq _).symm)

omit [Fintype F] in
private theorem common (hu : e ∈ covers G T U) (hw : e ∈ covers G T W)
    (he : arm G e U = arm G e W) : (U ∩ W).Nonempty := by
  rw [arm,arm,decide_eq_decide] at he
  have h := crosses.mp (mem_sdiff.mp hu).1
  have h' := crosses.mp (mem_sdiff.mp hw).1
  by_cases hm : left G e ∈ U
  · exact ⟨_,mem_inter.mpr ⟨hm,he.mp hm⟩⟩
  exact ⟨right G e,mem_inter.mpr ⟨by grind,by grind⟩⟩

private theorem ranks (hc : Connected G T) (hu : Rooted G T r U)
    (he : e ∈ covers G T U) (hf : left G f ∈ U ∧ right G f ∈ U) :
    (above G T r e).card < (above G T r f).card := by
  have hx := crosses.mp (mem_sdiff.mp he).1
  have hsub : above G T r e ⊆ above G T r f := by
    intro W hw
    obtain ⟨hw',hl,hr⟩ := mem_above.mp hw
    have hi : (U ∩ W).Nonempty := by
      rcases hx with h | h
      · exact ⟨_,mem_inter.mpr ⟨h.1,hl⟩⟩
      · exact ⟨_,mem_inter.mpr ⟨h.1,hr⟩⟩
    rcases hu.nested hc hw' hi with h | h
    · exact mem_above.mpr ⟨hw',h hf.1,h hf.2⟩
    · exact (hx.elim (fun h' => h'.2 (h hr)) (fun h' => h'.2 (h hl))).elim
  apply card_lt_card
  refine (ssubset_iff_of_subset hsub).mpr ⟨U,mem_above.mpr ⟨hu,hf⟩,?_⟩
  intro h
  obtain ⟨_,hl,hr⟩ := mem_above.mp h
  exact hx.elim (fun h' => h'.2 hr) (fun h' => h'.2 hl)

private theorem subset (hc : Connected G T) (hw : Rooted G T r W) (hs : U ⊆ W)
    (he : e ∈ covers G T W) {D : Finset E}
    (hd : ∀ f ∈ D, (above G T r f).card ≤ (above G T r e).card) :
    covers G T U ∩ D ⊆ covers G T W ∩ D := by
  intro f hf
  obtain ⟨hf',hd'⟩ := mem_inter.mp hf
  obtain ⟨hout,hnot⟩ := mem_sdiff.mp hf'
  refine mem_inter.mpr ⟨mem_sdiff.mpr ⟨?_,hnot⟩,hd'⟩
  rw [crosses]
  have hn : ¬ (left G f ∈ W ∧ right G f ∈ W) :=
    fun h => (hd f hd').not_gt (ranks hc hw he h)
  rcases crosses.mp hout with ⟨hl,_⟩ | ⟨hr,_⟩
  · exact .inl ⟨hs hl,fun h => hn ⟨hs hl,h⟩⟩
  · exact .inr ⟨hs hr,fun h => hn ⟨h,hs hr⟩⟩

/-- All rooted bridge cuts, each with its set of remaining links. -/
noncomputable def system (hs : HalfSafe G) (hl : Leaf G) (hc : Connected G T)
    (hm : Matching G T) (hr : ¬ Special G T r) :
    Coloring.System {U : Finset V // Rooted G T r U} E where
  row U := covers G T U.val
  rank e := (above G T r e).card
  arm e U := arm G e U.val
  enough U := U.property.1.enough hs
  nested e D hd U W hu hw he := by
    rcases Rooted.nested hc U.property W.property (common hu hw he) with h | h
    · exact .inl (subset hc W.property h hw hd)
    · exact .inr (subset hc U.property h hu hd)
  unique e U W hu hw heu hew he := by
    obtain ⟨a,ha,_⟩ := U.property.1.singleton hs hl hr U.property.2 hu
    obtain ⟨b,hb,_⟩ := W.property.1.singleton hs hl hr W.property.2 hw
    obtain ⟨v,hv⟩ := common heu hew he
    rw [ha,hb,mem_inter,mem_singleton,mem_singleton] at hv
    exact Subtype.ext (ha.trans ((congrArg (fun x => ({x} : Finset V))
      (hv.1.symm.trans hv.2)).trans hb.symm))
  matching U W X e f hu hw hx hne hne' heu hew hfu hfx := by
    obtain ⟨a,ha,ha'⟩ := U.property.1.singleton hs hl hr U.property.2 hu
    obtain ⟨b,hb,hb'⟩ := W.property.1.singleton hs hl hr W.property.2 hw
    obtain ⟨c,hc,hc'⟩ := X.property.1.singleton hs hl hr X.property.2 hx
    rw [ha] at heu hfu
    rw [hb] at hew
    rw [hc] at hfx
    exact hm.unique a b c e f ha' hb' hc' (fun h => hne (Subtype.ext (by rw [ha,hb,h])))
      (fun h => hne' (Subtype.ext (by rw [ha,hc,h]))) heu hew hfu hfx

end Order

/-- A direct incidence proof of the five-of-eight coloring on the original
paid labels. It also covers empty graphs and links crossing no bridge. -/
theorem color_bridges (hs : HalfSafe G) (hl : Leaf G) (hc : Connected G T)
    (hm : Matching G T) :
    ∃ C : E → Coloring.Palette, (∀ e, (C e).card = 5) ∧
      ∀ U, Thin G T U → ∀ k : Fin 8, ∃ e ∈ covers G T U, k ∈ C e := by
  by_cases hn : Nonempty V
  · obtain ⟨r,hr⟩ := hm.root hn
    obtain ⟨C,hcard,h⟩ := (Order.system hs hl hc hm hr).color
    refine ⟨C,hcard,?_⟩
    intro U hu k
    by_cases hmem : r ∈ U
    · have h' : ∃ e ∈ covers G T Uᶜ, k ∈ C e :=
        h ⟨Uᶜ,hu.compl,notMem_compl.mpr hmem⟩ k
      rwa [covers_compl] at h'
    exact h ⟨U,hu,hmem⟩ k
  · obtain ⟨P,_,hp⟩ := exists_subset_card_eq
      (s := (univ : Coloring.Palette)) (n := 5) (by decide)
    exact ⟨fun _ => P,fun _ => hp,fun _ h => (hn ⟨h.1.1.choose⟩).elim⟩

end MAP.Weighted
