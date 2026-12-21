/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleBuyLinks

/-!
# Comparing cuts on an alternating cycle with the original cuts

A shore on original vertices determines a side for every point of the
cycle. Every crossing pair of points comes from a distinct crossing
free label, and the same holds for the selected paid labels.
-/

@[expose] public section
namespace MAP.Endpoint.Cycle

open Finset MAP.EvenCuts Cslib.Multigraph Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} {G : Network V F E} {A : Finset G.Block}
    [DecidableEq V] [DecidableEq F] [Fintype F] [Fintype V]
    {hm : G.FreeMatching} {o : Orientation G} {T : Finset (Point G A)}
    {N : Finset (Sym2 (Point G A))} {p q : Point G A} {x : V} {X : Finset V}

noncomputable def side (G : Network V F E) (A : Finset G.Block) (hm : G.FreeMatching)
    (o : Orientation G) (X : Finset V) : Finset (Point G A) := by
  classical
  exact univ.filter fun p => ∃ x ∈ X, Admits G A hm o ∅ x p

theorem mem_side (hp : p ≠ none) (hx : Admits G A hm o ∅ x p) :
    p ∈ side G A hm o X ↔ x ∈ X := by
  unfold side
  rw [mem_filter]
  constructor
  · rintro ⟨_,y,hy,had⟩
    exact admits_unique hp had hx ▸ hy
  · exact fun h => ⟨mem_univ _,x,h,hx⟩

variable (hr : none ∉ T) (hclosed : ∀ p ∈ T, ∀ q, s(p,q) ∈ matching G A → q ∈ T)
    (hcov : matchedFinset N = T) {sel : ↥N → E}
    (hsel : ∀ a, Realizes G A hm o a.val (sel a))

include hcov hsel in
private theorem has_vertex (hp : p ∈ T) : ∃ x, Admits G A hm o ∅ x p := by
  rw [← hcov] at hp
  obtain ⟨_,a,ha,hpa⟩ := mem_filter.mp hp
  obtain ⟨u,v,x,y,he,_,hx,hy⟩ := hsel ⟨a,ha⟩
  change a = s(u,v) at he
  rw [he] at hpa
  rcases Sym2.mem_iff.mp hpa with rfl | rfl
  · exact ⟨_,hx⟩
  · exact ⟨_,hy⟩

include hclosed hcov hsel in
theorem pairs_le (X : Finset V) :
    (edgeCut pair (side G A hm o X) ∩ blocks T).card ≤ (edgeCut G.free X).card := by
  have hsub :
      (edgeCut pair (side G A hm o X) ∩ blocks T).image Subtype.val ⊆
        (edgeCut G.free X).image (Sum.inl : F → G.Block) := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    obtain ⟨hit,hb⟩ := mem_inter.mp hi
    obtain ⟨x,hx⟩ := has_vertex hcov hsel ((mem_blocks hclosed i false).mp hb)
    obtain ⟨y,hy⟩ := has_vertex hcov hsel ((mem_blocks hclosed i true).mp hb)
    have he : pair i = s(some (i,false),some (i,true)) := rfl
    rw [mem_cut_of_eq he,mem_side (by simp) hx,mem_side (by simp) hy] at hit
    have hne : x ≠ y := by
      rintro rfl
      rcases hit with h | h <;> exact h.2 h.1
    have heq := (admits_block hx).trans (admits_block hy).symm
    obtain ⟨f,hf⟩ := (G.same_block_iff hm hne).mp heq
    refine mem_image.mpr ⟨f,(mem_cut_of_eq hf).mpr hit,?_⟩
    exact (((G.blockOf_eq_pair hm).mpr (by rw [hf]; simp)).symm.trans (admits_block hx))
  have hc := card_le_card hsub
  rwa [card_image_of_injective _ Subtype.val_injective,card_image_of_injective _
    Sum.inl_injective] at hc

variable [Fintype E] [DecidableEq E]

include hr hcov hsel in
theorem labels_le (hi : Function.Injective sel) (X : Finset V) :
    (edgeCut (fun a : ↥N => a.val) (side G A hm o X) ∩ univ).card ≤
      (edgeCut G.paid X ∩ univ.image sel).card := by
  have hsub : (edgeCut (fun a : ↥N => a.val) (side G A hm o X) ∩ univ).image sel ⊆
      edgeCut G.paid X ∩ univ.image sel := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    obtain ⟨hp,hu⟩ := mem_inter.mp ha
    refine mem_inter.mpr ⟨?_,mem_image_of_mem _ hu⟩
    obtain ⟨p,q,x,y,he,hd,hx,hy⟩ := hsel a
    have hnp : p ≠ none := fun h =>
      hr (h ▸ in_cycle hcov a.property (show p ∈ a.val by rw [he]; simp))
    have hnq : q ≠ none := fun h =>
      hr (h ▸ in_cycle hcov a.property (show q ∈ a.val by rw [he]; simp))
    rw [mem_cut_of_eq (G := fun a : ↥N => a.val) (e := a) he,
      mem_side hnp hx,mem_side hnq hy] at hp
    exact (mem_cut_of_eq hd).mpr hp
  have hc := card_le_card hsub
  rwa [card_image_of_injective _ hi] at hc

end MAP.Endpoint.Cycle
