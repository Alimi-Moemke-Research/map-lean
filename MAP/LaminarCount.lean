/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LaminarBasisCore
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting a laminar family by its inclusion forest

The maximal sets are the roots. Every other member occurs among the
children of exactly one parent. Summing a local inequality over all nodes
gives the bound on the number of sets, with a saving for each root.
-/

@[expose] public section
namespace MAP.Laminar

open Finset

variable {V : Type} [DecidableEq V] (L : Finset (Finset V))

/-- The maximal members of a finite family. -/
def roots : Finset (Finset V) := L.filter fun S => ∀ T ∈ L, ¬ S ⊂ T

/-- Maximal family members properly contained in S. -/
def children (S : Finset V) : Finset (Finset V) := roots (L.filter fun T => T ⊂ S)

variable {L} {R S T U : Finset V}

@[simp] theorem mem_roots :
    S ∈ roots L ↔ S ∈ L ∧ ∀ T ∈ L, ¬ S ⊂ T := mem_filter

theorem mem_children :
    T ∈ children L S ↔ T ∈ L ∧ T ⊂ S ∧ ∀ U ∈ L, U ⊂ S → ¬ T ⊂ U := by
  simp only [children,mem_roots,mem_filter,and_imp,and_assoc]

theorem roots_subset (L : Finset (Finset V)) : roots L ⊆ L := filter_subset _ _

theorem children_subset (L : Finset (Finset V)) (S : Finset V) : children L S ⊆ L :=
  fun _ h => (mem_children.mp h).1

theorem child_ssubset (h : T ∈ children L S) : T ⊂ S := (mem_children.mp h).2.1

theorem children_union_subset (L : Finset (Finset V)) (S : Finset V) :
    (children L S).biUnion id ⊆ S := by
  intro v hv
  obtain ⟨T,hT,hv⟩ := mem_biUnion.mp hv
  exact (child_ssubset hT).1 hv

/-- Every member lies in a root. -/
theorem exists_root (hS : S ∈ L) : ∃ T ∈ roots L, S ⊆ T := by
  let D := L.filter fun T => S ⊆ T
  have hn : D.Nonempty := ⟨S,mem_filter.mpr ⟨hS,Subset.rfl⟩⟩
  obtain ⟨T,hT,hm⟩ := exists_max_image D Finset.card hn
  obtain ⟨hT,hs⟩ := mem_filter.mp hT
  refine ⟨T,mem_roots.mpr ⟨hT,?_⟩,hs⟩
  intro U hU htu
  exact (card_lt_card htu).not_ge (hm U (mem_filter.mpr ⟨hU,hs.trans htu.1⟩))

theorem roots_nonempty (h : L.Nonempty) : (roots L).Nonempty := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨T,hT,_⟩ := exists_root hS
  exact ⟨T,hT⟩

/-- Every proper descendant lies in a child. -/
theorem exists_child (hT : T ∈ L) (hts : T ⊂ S) :
    ∃ U ∈ children L S, T ⊆ U :=
  exists_root (show T ∈ L.filter (fun T => T ⊂ S) from mem_filter.mpr ⟨hT,hts⟩)

/-- Every nonroot member has a parent. -/
theorem exists_parent (hS : S ∈ L) (hn : S ∉ roots L) : ∃ T ∈ L, S ∈ children L T := by
  let D := L.filter fun T => S ⊂ T
  have hd : D.Nonempty := by
    by_contra he
    exact hn (mem_roots.mpr ⟨hS,fun T hT hs => he ⟨T,mem_filter.mpr ⟨hT,hs⟩⟩⟩)
  obtain ⟨T,hT,hm⟩ := exists_min_image D Finset.card hd
  obtain ⟨hT,hs⟩ := mem_filter.mp hT
  refine ⟨T,hT,mem_children.mpr ⟨hS,hs,?_⟩⟩
  intro U hU hut hsu
  exact (card_lt_card hut).not_ge (hm U (mem_filter.mpr ⟨hU,hsu⟩))

theorem child_not_root (hS : S ∈ L) (hT : T ∈ children L S) : T ∉ roots L :=
  fun h => (mem_roots.mp h).2 S hS (child_ssubset hT)

variable (hl : IsLaminar L) (hne : ∀ S ∈ L, S.Nonempty)

include hl in
theorem roots_disjoint : (roots L : Set (Finset V)).PairwiseDisjoint id := by
  intro S hs T ht hne
  obtain ⟨hs,hm⟩ := mem_roots.mp hs
  obtain ⟨ht,hn⟩ := mem_roots.mp ht
  rcases hl S hs T ht with hd | hs' | ht'
  · exact hd
  · exact (hm T ht (Finset.ssubset_iff_subset_ne.mpr ⟨hs',hne⟩)).elim
  · exact (hn S hs (Finset.ssubset_iff_subset_ne.mpr ⟨ht',hne.symm⟩)).elim

include hl in
theorem children_disjoint (S : Finset V) :
    (children L S : Set (Finset V)).PairwiseDisjoint id :=
  roots_disjoint (hl.mono (filter_subset _ _))

include hl in
theorem parent_unique (hS : S ∈ L) (hT : T ∈ L) (hu : U.Nonempty)
    (hus : U ∈ children L S) (hut : U ∈ children L T) : S = T := by
  by_contra hn
  obtain ⟨v,hv⟩ := hu
  obtain ⟨_,hs,hs'⟩ := mem_children.mp hus
  obtain ⟨_,ht,ht'⟩ := mem_children.mp hut
  rcases hl S hS T hT with hd | hsT | htS
  · exact disjoint_left.mp hd (hs.1 hv) (ht.1 hv)
  · exact ht' S hS (Finset.ssubset_iff_subset_ne.mpr ⟨hsT,hn⟩) hs
  · exact hs' T hT (Finset.ssubset_iff_subset_ne.mpr ⟨htS,Ne.symm hn⟩) ht

theorem union_children (L : Finset (Finset V)) :
    L.biUnion (children L) = L \ roots L := by
  ext T
  rw [mem_biUnion,mem_sdiff]
  exact ⟨fun ⟨S,hS,hT⟩ => ⟨children_subset _ _ hT,child_not_root hS hT⟩,
    fun h => exists_parent h.1 h.2⟩

include hl hne in
/-- Each nonroot is counted by exactly one parent. -/
theorem sum_nodes {A : Type*} [AddCommMonoid A] (f : Finset V → A) :
    ∑ S ∈ L, f S = ∑ S ∈ roots L, f S + ∑ S ∈ L, ∑ T ∈ children L S, f T := by
  have hd : (L : Set (Finset V)).PairwiseDisjoint (children L) := by
    intro S hS T hT hn
    refine disjoint_left.mpr fun U hsu htu => hn ?_
    exact parent_unique hl hS hT (hne U (children_subset _ _ hsu)) hsu htu
  rw [← sum_biUnion hd,union_children,add_comm,sum_sdiff (roots_subset L)]

include hl in
private theorem node_bound (hs : S.Nonempty) :
    2 + 2 * ∑ T ∈ children L S, T.card ≤ 2 * S.card + (children L S).card := by
  by_cases hb : 2 ≤ (children L S).card
  · have hc := card_le_card (children_union_subset L S)
    rw [card_biUnion (children_disjoint hl S)] at hc
    simp only [id_eq] at hc
    omega
  by_cases h0 : (children L S).card = 0
  · rw [card_eq_zero.mp h0,sum_empty,card_empty]
    have := card_pos.mpr hs
    omega
  obtain ⟨T,ht⟩ := card_eq_one.mp (show (children L S).card = 1 by omega)
  have hc := card_lt_card (child_ssubset (show T ∈ children L S by simp [ht]))
  rw [ht,sum_singleton,card_singleton]
  omega

include hl hne in
/-- Each tree on r ground elements has at most 2r − 1 nodes. -/
theorem card_add_roots_bound :
    L.card + (roots L).card ≤ 2 * ((roots L).biUnion id).card := by
  have hc := sum_nodes hl hne Finset.card
  have hn := sum_nodes hl hne (fun _ => (1 : ℕ))
  simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at hn
  have hb := sum_le_sum fun S hS => node_bound hl (hne S hS)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Nat.cast_id] at hb
  rw [card_biUnion (roots_disjoint hl)]
  simp only [id_eq]
  omega

include hl in
/-- A laminar family of nonempty subsets of R has size at most 2|R| − 1. -/
theorem card_bound (hs : ∀ S ∈ L, S ⊆ R) (hne : ∀ S ∈ L, S.Nonempty) :
    L.card ≤ 2 * R.card - 1 := by
  by_cases hc : L.Nonempty
  · have hp := card_pos.mpr (roots_nonempty hc)
    have hu : (roots L).biUnion id ⊆ R := by
      intro v hv
      obtain ⟨T,hT,hv⟩ := mem_biUnion.mp hv
      exact hs T (roots_subset _ hT) hv
    have := card_le_card hu
    have := card_add_roots_bound hl hne
    omega
  · rw [not_nonempty_iff_eq_empty.mp hc,card_empty]
    exact Nat.zero_le _

end MAP.Laminar
