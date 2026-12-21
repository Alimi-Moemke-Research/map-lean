/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedBridges
import MAP.EvenCuts

/-!
# Pairing the half-links at weak vertices

Choose a maximal packing of pairwise disjoint two-label boundaries.
Hitting each chosen pair prevents its vertex from being special. Every
special vertex has a covered incident label, and that label cannot go
to another special vertex. Thus at most one label remains available
to join special vertices.
-/

@[expose] public section
namespace MAP.Weighted

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.EvenCuts

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E)

def Weak (v : V) : Prop :=
  (edgeCut G.free {v}).card = 1 ∧ (edgeCut G.paid {v}).card = 2

def Packing (K : Finset (Finset E)) : Prop :=
  (∀ A ∈ K, ∃ v, Weak G v ∧ edgeCut G.paid {v} = A) ∧
  ∀ A ∈ K, ∀ B ∈ K, A ≠ B → Disjoint A B

theorem maximal_pairs :
    ∃ K : Finset (Finset E), Packing G K ∧
      ∀ v, Weak G v → ∃ A ∈ K, (A ∩ edgeCut G.paid {v}).Nonempty := by
  classical
  let choices := univ.filter (Packing G)
  have hn : choices.Nonempty := ⟨∅,by simp [choices,Packing]⟩
  obtain ⟨K,hK,hmax⟩ := exists_max_image choices Finset.card hn
  obtain ⟨hw,hd⟩ := (mem_filter.mp hK).2
  refine ⟨K,⟨hw,hd⟩,?_⟩
  intro v hv
  let B := edgeCut G.paid {v}
  by_contra h
  have hh (A : Finset E) (ha : A ∈ K) : Disjoint A B :=
    disjoint_left.mpr fun e he hb => h ⟨A,ha,e,mem_inter.mpr ⟨he,hb⟩⟩
  have hb : B ∉ K := by
    intro hm
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < B.card by rw [show B.card = 2 from hv.2]; decide)
    exact disjoint_left.mp (hh B hm) he he
  have hc : insert B K ∈ choices := by
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · intro A ha
      rcases mem_insert.mp ha with rfl|ha
      · exact ⟨v,hv,rfl⟩
      exact hw _ ha
    intro A ha C hc hne
    rcases mem_insert.mp ha with hA|hA <;> rcases mem_insert.mp hc with hC|hC
    · exact (hne (hA.trans hC.symm)).elim
    · rw [hA]; exact (hh C hC).symm
    · rw [hC]; exact hh A hA
    · exact hd _ hA _ hC hne
  have ht := hmax _ hc
  rw [card_insert_of_notMem hb] at ht
  omega

variable {G} {T : Finset E} {a b c : V}

theorem Special.weak (hs : HalfSafe G) (h : Special G T a) :
    Weak G a ∧ covers G T {a} = edgeCut G.paid {a} := by
  have h1 := h.1.2
  have h2 := h.2
  unfold cutCount at h1
  unfold covers at h2
  have hh := hs {a} h.1.1
  have hc := card_sdiff_add_card_inter (edgeCut G.paid {a}) T
  have hp : (edgeCut G.paid {a} ∩ T).card = 0 := by omega
  refine ⟨⟨by omega,by omega⟩,?_⟩
  exact eq_of_subset_of_card_le sdiff_subset (by unfold covers; omega)

omit [Fintype F] [DecidableEq E] in
private theorem two_ends (G : Network V F E) {e : E} (hne : a ≠ b)
    (ha : e ∈ edgeCut G.paid {a}) (hb : e ∈ edgeCut G.paid {b})
    (hc : e ∈ edgeCut G.paid {c}) : c = a ∨ c = b := by
  obtain ⟨u,v,he⟩ : ∃ u v, G.paid e = s(u,v) := by
    obtain ⟨u,v⟩ := G.paid e
    exact ⟨u,v,rfl⟩
  simp only [mem_cut_of_eq he,mem_singleton] at ha hb hc
  grind

/-- The matching condition on residual links follows from pair coverage. -/
theorem pairs_matching (G : Network V F E) (hs : HalfSafe G) :
    ∃ K : Finset (Finset E), (∀ A ∈ K, A.card = 2) ∧
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → Disjoint A B) ∧
      ∀ T : Finset E, (∀ A ∈ K, (A ∩ T).Nonempty) → Matching G T := by
  obtain ⟨K,⟨hw,hd⟩,hmax⟩ := maximal_pairs G
  refine ⟨K,?_,hd,?_⟩
  · intro A ha
    obtain ⟨v,hv,rfl⟩ := hw A ha
    exact hv.2
  intro T ht
  have none (u : V) (hu : Special G T u) : edgeCut G.paid {u} ∉ K := by
    intro hk
    obtain ⟨e,he⟩ := ht _ hk
    obtain ⟨h,h'⟩ := mem_inter.mp he
    rw [← (hu.weak hs).2] at h
    exact (mem_sdiff.mp h).2 h'
  have avoid {u v : V} {e : E} (hu : Special G T u) (hv : Special G T v) (hne : u ≠ v)
      (he : e ∈ covers G T {u}) (he' : e ∈ covers G T {v}) :
      ∀ A ∈ K, e ∉ A := by
    intro A ha h
    obtain ⟨w,_,rfl⟩ := hw _ ha
    rcases two_ends G hne (mem_sdiff.mp he).1 (mem_sdiff.mp he').1 h with rfl|rfl
    · exact none _ hu ha
    · exact none _ hv ha
  constructor
  · rintro ⟨u⟩
    by_cases h : Special G T u
    · obtain ⟨A,ha,_⟩ := hmax _ (h.weak hs).1
      obtain ⟨v,_,rfl⟩ := hw A ha
      exact ⟨v,fun hv => none _ hv ha⟩
    exact ⟨u,h⟩
  · intro a b c e f ha hb hc hab hac hea heb hfa hfc
    obtain ⟨A,hA,g,hg⟩ := hmax a (ha.weak hs).1
    obtain ⟨hg',hga⟩ := mem_inter.mp hg
    have hg₁ : g ≠ e := fun h => avoid ha hb hab hea heb A hA (h ▸ hg')
    have hg₂ : g ≠ f := fun h => avoid ha hc hac hfa hfc A hA (h ▸ hg')
    obtain ⟨i,j,_,he⟩ := card_eq_two.mp ha.2
    rw [← (ha.weak hs).2] at hga
    rw [he] at hga hea hfa
    simp only [mem_insert,mem_singleton] at hga hea hfa
    grind

end MAP.Weighted
