/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SegmentCuts

/-!
# Chains defined by terminal traces

Orient cuts separately in each tree, away from a chosen terminal.
Among cuts separating terminals of that tree, equal terminal traces
form a chain. The portions of consecutive differences inside the
corresponding trees are disjoint, even across different chains.
-/

@[expose] public section
noncomputable section
namespace MAP.Segment

open Finset MAP.Forest Cslib.Multigraph MAP.EvenCuts

variable {V F E : Type} [Fintype V] [DecidableEq V] [Fintype F]
    {G : Network V F E} {K J S T W : Finset V} {O : Finset (Finset V)}
    {p : Finset V → V}

def Anchors (G : Network V F E) (p : Finset V → V) : Prop :=
  ∀ K ∈ parts G, p K ∈ ends G K

def Whole (G : Network V F E) (p : Finset V → V) (S : Finset V) : Prop :=
  ∀ K ∈ parts G, ∀ v ∈ ends G K, v ∈ S ↔ p K ∈ S

theorem Whole.compl (h : Whole G p S) : Whole G p Sᶜ := by
  intro K hK v hv
  rw [mem_compl,mem_compl,h K hK v hv]

def slice (G : Network V F E) (p : Finset V → V) (O : Finset (Finset V))
    (K : Finset V) : Finset (Finset V) :=
  O.filter fun S => p K ∉ S ∧ (ends G K ∩ S).Nonempty

@[simp] theorem mem_slice :
    S ∈ slice G p O K ↔ S ∈ O ∧ p K ∉ S ∧ (ends G K ∩ S).Nonempty := by
  simp [slice]

abbrev Triple (V : Type) := Finset V × Finset V × Finset V

structure Gap (G : Network V F E) (p : Finset V → V) (O : Finset (Finset V))
    (K S T : Finset V) : Prop where
  tree : K ∈ parts G
  left : S ∈ slice G p O K
  right : T ∈ slice G p O K
  child : S ∈ Laminar.children O T
  trace_eq : ends G K ∩ S = ends G K ∩ T

def gaps (G : Network V F E) (p : Finset V → V) (O : Finset (Finset V)) :
    Finset (Triple V) := by
  classical
  exact univ.filter fun i => Gap G p O i.1 i.2.1 i.2.2

@[simp] theorem mem_gaps :
    (K,S,T) ∈ gaps G p O ↔ Gap G p O K S T := by
  classical
  simp [gaps]

def inside (i : Triple V) := (i.2.2 \ i.2.1) ∩ i.1

def outside (i : Triple V) := (i.2.2 \ i.2.1) \ i.1

theorem Gap.avoids (h : Gap G p O K S T) :
    inside (K,S,T) ⊆ univ \ terminals G := by
  intro v hv
  obtain ⟨hw,hk⟩ := mem_inter.mp hv
  obtain ⟨ht,hs⟩ := mem_sdiff.mp hw
  refine mem_sdiff.mpr ⟨mem_univ _,fun hv => hs ?_⟩
  have he : v ∈ ends G K ∩ T := mem_inter.mpr ⟨mem_ends.mpr ⟨hk,hv⟩,ht⟩
  exact (mem_inter.mp (h.trace_eq.symm ▸ he : v ∈ ends G K ∩ S)).2

variable [Fintype E] {x : E → ℝ}

theorem Shores.laminar (ho : Shores G x O) (p : Finset V → V) (K : Finset V) :
    Laminar.IsLaminar (slice G p O K) :=
  fun _ hs _ ht => laminar_at (ho.compatible _ (mem_slice.mp hs).1 _ (mem_slice.mp ht).1)
    (mem_slice.mp hs).2.1 (mem_slice.mp ht).2.1

theorem Shores.cross (ho : Shores G x O) (hp : Anchors G p)
    (hk : K ∈ parts G) (hs : S ∈ slice G p O K) :
    (edgeCut G.free S).card = 1 ∧ ∀ f ∈ edgeCut G.free S, f ∈ edges G K := by
  obtain ⟨h,hr,v,hv⟩ := mem_slice.mp hs
  obtain ⟨he,hv⟩ := mem_inter.mp hv
  obtain ⟨f,hf,hk'⟩ := split_exits hk S (mem_ends.mp he).1 (mem_ends.mp (hp _ hk)).1 hv hr
  have heq : edgeCut G.free S = {f} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hf)
      (by rw [card_singleton]; exact ho.small _ h)).symm
  rw [heq,card_singleton]
  simpa using hk'

theorem Shores.other (ho : Shores G x O) (hp : Anchors G p)
    (hk : K ∈ parts G) (hs : S ∈ slice G p O K)
    (hj : J ∈ parts G) (hne : J ≠ K) {u v : V} (hu : u ∈ J) (hv : v ∈ J) :
    u ∈ S ↔ v ∈ S := by
  have h (a b : V) (ha : a ∈ J) (hb : b ∈ J) (ha' : a ∈ S) : b ∈ S := by
    by_contra hb'
    obtain ⟨f,hf,hj'⟩ := split_exits hj S ha hb ha' hb'
    obtain ⟨a,b,he⟩ : ∃ a b, G.free f = s(a,b) := by
      obtain ⟨a,b⟩ := G.free f
      exact ⟨a,b,rfl⟩
    have hab : a ∈ G.free f := by rw [he]; exact Sym2.mem_mk_left ..
    exact hne (part_unique hj hk (mem_edges.mp hj' _ hab)
      (mem_edges.mp ((ho.cross hp hk hs).2 f hf) _ hab))
  exact ⟨h _ _ hu hv,h _ _ hv hu⟩

theorem Gap.whole (h : Gap G p O K S T) (ho : Shores G x O) (hp : Anchors G p) :
    Whole G p (T \ S) := by
  intro J hj v hv
  by_cases hn : J = K
  · subst J
    have ha (u : V) (hu : u ∈ ends G K) : u ∉ T \ S := by
      intro hw
      have hh := h.avoids (show u ∈ inside (K,S,T) from
        mem_inter.mpr ⟨hw,(mem_ends.mp hu).1⟩)
      exact (mem_sdiff.mp hh).2 (mem_ends.mp hu).2
    exact iff_of_false (ha v hv) (ha _ (hp K hj))
  · have hh := (mem_ends.mp hv).1
    have hr := (mem_ends.mp (hp _ hj)).1
    rw [mem_sdiff,mem_sdiff,ho.other hp h.tree h.left hj hn hh hr,
      ho.other hp h.tree h.right hj hn hh hr]

omit [Fintype E] in
theorem Gap.no_middle (h : Gap G p O K S T) (hw : Whole G p W) (hs : S ⊂ W) (ht : W ⊂ T) :
    False := by
  obtain ⟨v,hv⟩ := (mem_slice.mp h.left).2.2
  obtain ⟨he,hv⟩ := mem_inter.mp hv
  exact (mem_slice.mp h.right).2.1 (ht.1 ((hw K h.tree v he).mp (hs.1 hv)))

omit [Fintype E] in
theorem Gap.compatible (h : Gap G p O K S T)
    (hw : Whole G p W) (hs : ¬ Crossing W S) (ht : ¬ Crossing W T) :
    ¬ Crossing (T \ S) W := by
  intro hc
  rcases between_of_crossing hc (fun hh => hs hh.symm) (fun hh => ht hh.symm) with
    ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact h.no_middle hw h₁ h₂
  · exact h.no_middle hw.compl h₁ h₂

private theorem outer_eq {A B : Finset V} {v : V}
    (ho : Shores G x O) (h : Gap G p O K S T) (g : Gap G p O K A B)
    (hv : v ∈ inside (K,S,T)) (hw : v ∈ inside (K,A,B)) (hs : T ⊆ B) : T = B := by
  obtain ⟨a,ha⟩ := (mem_slice.mp h.right).2.2
  have ha' : a ∈ ends G K ∩ A := by rw [g.trace_eq]; exact inter_subset_inter Subset.rfl hs ha
  have hn : ¬ T ⊆ A := fun he =>
    (mem_sdiff.mp (mem_inter.mp hw).1).2 (he (mem_sdiff.mp (mem_inter.mp hv).1).1)
  have ht : A ⊆ T := by
    rcases ho.laminar p K _ h.right _ g.left with hd|ht|ht
    · exact (disjoint_left.mp hd (mem_inter.mp ha).2 (mem_inter.mp ha').2).elim
    · exact (hn ht).elim
    · exact ht
  by_contra he
  exact (Laminar.mem_children.mp g.child).2.2 _ (mem_slice.mp h.right).1
    (Finset.ssubset_iff_subset_ne.mpr ⟨hs,he⟩) ⟨ht,hn⟩

theorem inside_disjoint (ho : Shores G x O) (p : Finset V → V) :
    (↑(gaps G p O) : Set (Triple V)).PairwiseDisjoint inside := by
  rintro ⟨K,S,T⟩ h ⟨J,A,B⟩ g hn
  replace h := mem_gaps.mp h
  replace g := mem_gaps.mp g
  refine disjoint_left.mpr fun v hv hw => hn ?_
  have he : K = J := part_unique h.tree g.tree (mem_inter.mp hv).2 (mem_inter.mp hw).2
  subst J
  have he : T = B := by
    rcases ho.laminar p K _ h.right _ g.right with hd|ht|ht
    · exact (disjoint_left.mp hd (mem_sdiff.mp (mem_inter.mp hv).1).1
        (mem_sdiff.mp (mem_inter.mp hw).1).1).elim
    · exact outer_eq ho h g hv hw ht
    · exact (outer_eq ho g h hw hv ht).symm
  subst B
  obtain ⟨a,ha⟩ := (mem_slice.mp h.right).2.2
  have hs : a ∈ S := (mem_inter.mp (h.trace_eq.symm ▸ ha : a ∈ ends G K ∩ S)).2
  have hg : a ∈ A := (mem_inter.mp (g.trace_eq.symm ▸ ha : a ∈ ends G K ∩ A)).2
  have he : S = A := by
    rcases ho.laminar p K _ h.left _ g.left with hd|ht|ht
    · exact (disjoint_left.mp hd hs hg).elim
    · by_contra hh
      exact (Laminar.mem_children.mp h.child).2.2 _ (mem_slice.mp g.left).1
        (Laminar.child_ssubset g.child) (Finset.ssubset_iff_subset_ne.mpr ⟨ht,hh⟩)
    · by_contra hh
      exact (Laminar.mem_children.mp g.child).2.2 _ (mem_slice.mp h.left).1
        (Laminar.child_ssubset h.child) (Finset.ssubset_iff_subset_ne.mpr ⟨ht,Ne.symm hh⟩)
  rw [he]

end MAP.Segment
