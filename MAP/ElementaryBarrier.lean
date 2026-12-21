/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ElementaryCore

/-!
# Barriers in a tough graph

The odd components confined to S survive deletion of S. By toughness
they exhaust the remaining graph whenever their number reaches |S|.
Applying this at the whole barrier gives equality in the matching count.
Applying it at a proper subset proves minimality.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph MAP.Separator MAP.Gallai
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {K L S T A C : Finset V} {D : Finset (Finset V)} {i : V}

omit [Fintype V] [DecidableRel G.Adj] in
private theorem connected_subset_closed (hK : (G.induce (K : Set V)).Connected)
    (hKT : K ⊆ T) (hi : i ∈ K) (hiL : i ∈ L)
    (closed : ∀ a ∈ L, ∀ b ∈ T, G.Adj a b → b ∈ L) :
    K ⊆ L := by
  let R := univ.filter fun v : (K : Set V) => v.val ∈ L
  have he : R = univ := by
    refine eq_univ_of_closed _ hK
      ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hiL⟩⟩ ?_
    intro a ha b hab
    exact mem_filter.mpr ⟨mem_univ _,closed _ (mem_filter.mp ha).2 _ (hKT b.property) hab⟩
  intro v hv
  have hm : (⟨v,hv⟩ : (K : Set V)) ∈ R := he.symm ▸ mem_univ _
  exact (mem_filter.mp hm).2

omit [Fintype V] in
theorem component_of_closed (hK : (G.induce (K : Set V)).Connected) (hKT : K ⊆ T)
    (closed : ∀ a ∈ K, ∀ b ∈ T, G.Adj a b → b ∈ K) :
    K ∈ inducedCompFinsets G T := by
  obtain ⟨⟨v,hv⟩⟩ := hK.nonempty
  have hm : v ∈ (inducedCompFinsets G T).biUnion id := by
    rw [biUnion_components]
    exact hKT hv
  obtain ⟨L,hL,hvL⟩ := mem_biUnion.mp hm
  have p := mem_inducedCompFinsets_props G _ hL
  have he : K = L := Subset.antisymm
    (connected_subset_closed hK hKT hv hvL p.closed)
    (connected_subset_closed p.connected p.subset hvL hv closed)
  exact he.symm ▸ hL

namespace Barrier

variable (h : Barrier G i A C D)
include h

theorem disjoint_component (hK : K ∈ D) : Disjoint A K :=
  h.ad.mono_right (subset_biUnion_of_mem id hK)

theorem confined_subset_components (hS : S ⊆ A) :
    confined D (neighborhood G) S ⊆ inducedCompFinsets G (univ \ S) := by
  intro K hK
  obtain ⟨hKD,hN⟩ := mem_filter.mp hK
  refine component_of_closed (h.connected _ hKD) (fun v hv =>
    mem_sdiff.mpr ⟨mem_univ _,fun hs => disjoint_left.mp (h.disjoint_component hKD) (hS hs) hv⟩) ?_
  intro a ha b hb hab
  by_contra hn
  exact (mem_sdiff.mp hb).2 (hN (mem_neighborhood.mpr ⟨hn,a,ha,hab.symm⟩))

theorem confined_all : confined D (neighborhood G) A = D :=
  filter_eq_self.mpr fun _ hK => h.neighbors_subset hK

theorem card_le_of_tough (ht : Tough G) : D.card ≤ A.card := by
  have hs := h.confined_subset_components (Subset.refl A)
  rw [h.confined_all] at hs
  exact (card_le_card hs).trans (ht A ⟨i,h.mem⟩)

theorem exact_count (ht : Tough G) : 2 * maxMatchingSize G = Fintype.card V := by
  have := h.count
  have := h.card_le
  have := h.card_le_of_tough ht
  omega

theorem components_eq (ht : Tough G) : D = inducedCompFinsets G (univ \ A) := by
  have hs := h.confined_subset_components (Subset.refl A)
  rw [h.confined_all] at hs
  exact eq_of_subset_of_card_le hs ((ht A ⟨i,h.mem⟩).trans h.card_le)

theorem minimal (ht : Tough G) : Minimal D (neighborhood G) A := by
  refine ⟨⟨i,h.mem⟩,by rw [h.confined_all]; exact h.card_le,?_⟩
  intro S hs hsA
  by_contra! hle
  have he := eq_of_subset_of_card_le (h.confined_subset_components hsA.1)
    ((ht S hs).trans hle)
  apply hsA.2
  intro a ha
  by_contra hn
  have hm : a ∈ (confined D (neighborhood G) S).biUnion id := by
    rw [he,biUnion_components]
    exact mem_sdiff.mpr ⟨mem_univ _,hn⟩
  obtain ⟨K,hK,haK⟩ := mem_biUnion.mp hm
  exact disjoint_left.mp (h.disjoint_component (mem_filter.mp hK).1) ha haK

theorem allowed_exit (ht : Tough G) (hK : K ∈ D)
    {u v : V} (hv : v ∈ K) (hu : u ∉ K) (hadj : G.Adj u v) : Allowed G u v :=
  h.allowed (Subset.refl _) (h.minimal ht) (by rwa [h.confined_all]) hv hu hadj

end Barrier

namespace Tough

variable (ht : Tough G) (hc : G.Connected)

include ht hc

/-- At odd order the existence of a nonexposable vertex would force
a barrier, and hence a perfect matching. -/
theorem factorCritical (ho : Odd (Fintype.card V)) : IsFactorCritical G := by
  by_contra hn
  obtain ⟨i,hi⟩ := exists_nonexposable G hc hn
  have := (barrier_of_nonexposable hi).exact_count ht
  obtain ⟨_,_⟩ := ho
  omega

theorem count (he : Even (Fintype.card V)) : 2 * maxMatchingSize G = Fintype.card V := by
  have hn : ¬ IsFactorCritical G := by
    intro h
    obtain ⟨v⟩ := hc.nonempty
    obtain ⟨M,hm,hc⟩ := ((factorCritical_iff G).mp h).2 v
    have hu := card_erase_add_one (mem_univ v)
    rw [← hc,matchedFinset_card_eq_two_mul hm,card_univ] at hu
    obtain ⟨_,_⟩ := he
    omega
  obtain ⟨_,hi⟩ := exists_nonexposable G hc hn
  exact (barrier_of_nonexposable hi).exact_count ht

end Tough

end MAP.Matching
