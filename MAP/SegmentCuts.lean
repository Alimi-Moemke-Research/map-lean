/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestParameters
public import MAP.BridgeRows
public import MAP.EvenCuts

/-!
# Compatible shores and consecutive differences

We keep both orientations of each tight cut meeting at most one free
label. A cut compatible with two nested shores can cross their
difference only if it has a shore strictly between them.
-/

@[expose] public section
noncomputable section
namespace MAP.Segment

open Finset MAP.TightRows MAP.EvenCuts MAP.Forest Cslib.Multigraph

variable {V F E : Type} [Fintype V] [DecidableEq V] {S T W : Finset V}

theorem laminar_at (h : ¬ Crossing S T) {r : V} (hs : r ∉ S) (ht : r ∉ T) :
    Disjoint S T ∨ S ⊆ T ∨ T ⊆ S := by
  by_contra! hn
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hn.2.1
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hn.2.2
  obtain ⟨c,hc,hc'⟩ := not_disjoint_iff.mp hn.1
  exact h ⟨⟨a,mem_sdiff.mpr ⟨ha,ha'⟩⟩,⟨c,mem_inter.mpr ⟨hc,hc'⟩⟩,
    ⟨b,mem_sdiff.mpr ⟨hb,hb'⟩⟩,⟨r,by simp [hs,ht]⟩⟩

private theorem between_of_contains (h : Crossing (T \ S) W) (ht : ¬ Crossing T W)
    (hs : S ⊆ W) : S ⊂ W ∧ W ⊂ T := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,_,⟨d,hd⟩⟩ := h
  simp only [mem_sdiff,mem_inter,mem_compl,mem_union] at ha hb hd
  refine ⟨⟨hs,fun hh => hb.1.2 (hh hb.2)⟩,?_,fun hh => ha.2 (hh ha.1.1)⟩
  intro c hc
  by_contra hc'
  have hn : d ∉ W := fun hw => hd (.inr hw)
  have hn' : d ∉ T := fun hu => hd (.inl ⟨hu,fun h => hn (hs h)⟩)
  exact ht ⟨⟨a,mem_sdiff.mpr ⟨ha.1.1,ha.2⟩⟩,⟨b,mem_inter.mpr ⟨hb.1.1,hb.2⟩⟩,
    ⟨c,mem_sdiff.mpr ⟨hc,hc'⟩⟩,⟨d,by simp [hn,hn']⟩⟩

theorem between_of_crossing (h : Crossing (T \ S) W) (hs : ¬ Crossing S W)
    (ht : ¬ Crossing T W) : (S ⊂ W ∧ W ⊂ T) ∨ (S ⊂ Wᶜ ∧ Wᶜ ⊂ T) := by
  by_cases hw : S ⊆ W
  · exact Or.inl (between_of_contains h ht hw)
  right
  refine between_of_contains h.compl_right (fun hc => ht (by simpa using hc.compl_right)) ?_
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hw
  obtain ⟨⟨d,hd⟩,⟨c,hc⟩,_⟩ := h
  simp only [mem_sdiff,mem_inter] at hd hc
  intro b hb
  apply mem_compl.mpr
  intro hb'
  exact hs ⟨⟨a,mem_sdiff.mpr ⟨ha,ha'⟩⟩,⟨b,mem_inter.mpr ⟨hb,hb'⟩⟩,
    ⟨c,mem_sdiff.mpr ⟨hc.2,hc.1.2⟩⟩,⟨d,by simp [hd.1.2,hd.2]⟩⟩

variable [Fintype F] [Fintype E] {G : Network V F E} {x : E → ℝ}
    {L O : Finset (Finset V)} {r : V}

structure Shores (G : Network V F E) (x : E → ℝ) (O : Finset (Finset V)) : Prop where
  compatible : ∀ S ∈ O, ∀ T ∈ O, ¬ Crossing S T
  closed : ∀ S ∈ O, Sᶜ ∈ O
  small : ∀ S ∈ O, (edgeCut G.free S).card ≤ 1
  tight : ∀ S ∈ O, TightRows.Tight G x 2 S

def both (G : Network V F E) (L : Finset (Finset V)) : Finset (Finset V) :=
  (L ∪ L.image (fun S => Sᶜ)).filter fun S => (edgeCut G.free S).card ≤ 1

omit [Fintype E] in
theorem mem_both : S ∈ both G L ↔ (S ∈ L ∨ Sᶜ ∈ L) ∧ (edgeCut G.free S).card ≤ 1 := by
  rw [both,mem_filter,mem_union]
  have h : S ∈ L.image (fun A => Aᶜ) ↔ Sᶜ ∈ L := by
    constructor
    · rintro h
      obtain ⟨A,ha,rfl⟩ := mem_image.mp h
      simpa using ha
    · intro hs
      exact mem_image.mpr ⟨Sᶜ,hs,compl_compl _⟩
  rw [h]

theorem both_shores (hL : L ⊆ oriented G x 2 r) (hl : Laminar.IsLaminar L) :
    Shores G x (both G L) := by
  have hn (A : Finset V) (ha : A ∈ L) (B : Finset V) (hb : B ∈ L) : ¬ Crossing A B := by
    rintro ⟨⟨u,hu⟩,⟨v,hv⟩,⟨w,hw⟩,_⟩
    rcases hl _ ha _ hb with hd|h|h
    · exact disjoint_left.mp hd (mem_inter.mp hv).1 (mem_inter.mp hv).2
    · exact (mem_sdiff.mp hu).2 (h (mem_sdiff.mp hu).1)
    · exact (mem_sdiff.mp hw).2 (h (mem_sdiff.mp hw).1)
  constructor
  · intro A ha B hb hc
    rcases (mem_both.mp ha).1 with ha|ha <;> rcases (mem_both.mp hb).1 with hb|hb
    · exact hn _ ha _ hb hc
    · exact hn _ ha _ hb hc.compl_right
    · exact hn _ ha _ hb hc.compl_left
    · exact hn _ ha _ hb hc.compl_left.compl_right
  · intro A ha
    rw [mem_both,compl_compl,edgeCut_compl]
    exact ⟨(mem_both.mp ha).1.symm,(mem_both.mp ha).2⟩
  · exact fun _ h => (mem_both.mp h).2
  · intro A ha
    rcases (mem_both.mp ha).1 with ha|ha
    · exact ((mem_oriented G x 2).mp (hL ha)).1
    · simpa only [compl_compl] using ((mem_oriented G x 2).mp (hL ha)).1.compl

theorem Shores.difference (h : Shores G x O) (hst : S ∈ Laminar.children O T)
    (ht : T ∈ O) (hw : W ∈ O) : ¬ Crossing (T \ S) W := by
  intro hc
  obtain ⟨hs,_,hn⟩ := Laminar.mem_children.mp hst
  rcases between_of_crossing hc (h.compatible _ hs _ hw) (h.compatible _ ht _ hw) with
    ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact hn _ hw h₂ h₁
  · exact hn _ (h.closed _ hw) h₂ h₁

end MAP.Segment
