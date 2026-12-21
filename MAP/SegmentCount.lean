/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SegmentChains
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting the first shores in the chains

A tree with branching excess d has at most 2 + d terminals. Their
traces, oriented away from an anchor terminal, form a laminar family.
Its size is at most 1 + 2d. We need one generator per trace.
-/

@[expose] public section
noncomputable section
namespace MAP.Segment

open Finset MAP.Forest Cslib.Multigraph

variable {V F E : Type} [Fintype V] [DecidableEq V] [Fintype F]
    {G : Network V F E} {K S T : Finset V} {O : Finset (Finset V)}
    {p : Finset V → V}

theorem terminal_count (hf : IsForest G) (hk : K ∈ parts G) :
    (ends G K).Nonempty ∧ (ends G K).card ≤ 2 + ∑ v ∈ K, (degree G v - 2) := by
  by_cases he : K.card = 1
  · obtain ⟨v,hv⟩ := part_nonempty hk
    have hu := hf.singleton_degree hk he hv
    have h := card_le_card (show ends G K ⊆ K from inter_subset_left)
    exact ⟨⟨v,mem_ends.mpr ⟨hv,mem_terminals.mpr (by omega)⟩⟩,by omega⟩
  have hh (v : V) (hv : v ∈ K) :
      degree G v + (if v ∈ terminals G then 1 else 0) = 2 + (degree G v - 2) := by
    have hd := part_degree_pos hk he hv
    simp only [mem_terminals]
    split <;> omega
  have hs := sum_congr (s₁ := K) rfl hh
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,sum_add_distrib,
    sum_const,smul_eq_mul] at hs
  have hd := hf.degree_part hk
  unfold ends
  rw [← card_pos]
  simp only [Nat.cast_id] at hs
  omega

theorem anchors (hf : IsForest G) (r : V) : ∃ p, Anchors G p := by
  have h (K : Finset V) : ∃ v, K ∈ parts G → v ∈ ends G K := by
    by_cases hk : K ∈ parts G
    · obtain ⟨v,hv⟩ := (terminal_count hf hk).1
      exact ⟨v,fun _ => hv⟩
    · exact ⟨r,fun h => (hk h).elim⟩
  choose p hp using h
  exact ⟨p,hp⟩

def heads (G : Network V F E) (p : Finset V → V) (O : Finset (Finset V))
    (K : Finset V) : Finset (Finset V) :=
  (slice G p O K).filter fun T =>
    ∀ S ∈ slice G p O K, ends G K ∩ S = ends G K ∩ T → ¬ S ⊂ T

theorem head_or_gap (hk : K ∈ parts G) (ht : T ∈ slice G p O K) :
    T ∈ heads G p O K ∨ ∃ S, Gap G p O K S T := by
  by_cases hh : T ∈ heads G p O K
  · exact Or.inl hh
  right
  let D := (slice G p O K).filter fun S => ends G K ∩ S = ends G K ∩ T ∧ S ⊂ T
  have hd : D.Nonempty := by
    by_contra hn
    exact hh (mem_filter.mpr ⟨ht,fun S hs he h => hn ⟨S,mem_filter.mpr ⟨hs,he,h⟩⟩⟩)
  obtain ⟨S,hs,hmax⟩ := exists_max_image D Finset.card hd
  obtain ⟨hs,he,hst⟩ := mem_filter.mp hs
  refine ⟨S,hk,hs,ht,Laminar.mem_children.mpr ⟨(mem_slice.mp hs).1,hst,?_⟩,he⟩
  intro W hw hwt hsw
  have he' : ends G K ∩ W = ends G K ∩ T :=
    Subset.antisymm (inter_subset_inter Subset.rfl hwt.1)
      (by rw [← he]; exact inter_subset_inter Subset.rfl hsw.1)
  have hw' : W ∈ slice G p O K := by
    rw [mem_slice,he']
    exact ⟨hw,fun h => (mem_slice.mp ht).2.1 (hwt.1 h),(mem_slice.mp ht).2.2⟩
  exact (card_lt_card hsw).not_ge (hmax _ (mem_filter.mpr ⟨hw',he',hwt⟩))

variable [Fintype E] {x : E → ℝ}

theorem head_count (hf : IsForest G) (ho : Shores G x O) (hp : Anchors G p)
    (hk : K ∈ parts G) :
    (heads G p O K).card ≤ 1 + 2 * ∑ v ∈ K, (degree G v - 2) := by
  let A := heads G p O K
  let f := fun S : Finset V => ends G K ∩ S
  have hn {S : Finset V} (hs : S ∈ A) : (f S).Nonempty := (mem_slice.mp (mem_filter.mp hs).1).2.2
  have hl : Laminar.IsLaminar A := (ho.laminar p K).mono (filter_subset _ _)
  have hi : (A.image f).card = A.card := by
    apply card_image_iff.mpr
    intro S hs T ht he
    by_contra hne
    rcases hl _ hs _ ht with hd|h|h
    · obtain ⟨v,hv⟩ := hn hs
      exact disjoint_left.mp hd (mem_inter.mp hv).2 (mem_inter.mp (he ▸ hv : v ∈ f T)).2
    · exact (mem_filter.mp ht).2 S (mem_filter.mp hs).1 he
        (Finset.ssubset_iff_subset_ne.mpr ⟨h,hne⟩)
    · exact (mem_filter.mp hs).2 T (mem_filter.mp ht).1 he.symm
        (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm hne⟩)
  have hlam : Laminar.IsLaminar (A.image f) := by
    intro U hu W hw
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hw
    rcases hl _ hs _ ht with hd|h|h
    · exact Or.inl (hd.mono inter_subset_right inter_subset_right)
    · exact Or.inr (Or.inl (inter_subset_inter Subset.rfl h))
    · exact Or.inr (Or.inr (inter_subset_inter Subset.rfl h))
  have hs : ∀ U ∈ A.image f, U ⊆ (ends G K).erase (p K) := by
    intro U hu
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    intro v hv
    obtain ⟨hv,hw⟩ := mem_inter.mp hv
    exact mem_erase.mpr ⟨fun h => (mem_slice.mp (mem_filter.mp hs).1).2.1 (h ▸ hw),hv⟩
  have hh := Laminar.card_bound hlam hs (by
    intro U hu
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
    exact hn hs)
  rw [hi,card_erase_of_mem (hp _ hk)] at hh
  have := (terminal_count hf hk).2
  change A.card ≤ _
  omega

def first (G : Network V F E) (p : Finset V → V) (O : Finset (Finset V)) :=
  (parts G).biUnion (heads G p O)

theorem first_count (hf : IsForest G) (ho : Shores G x O) (hp : Anchors G p) :
    (first G p O).card ≤ (parts G).card + 2 * branching G := by
  have hd := sum_biUnion (parts_pairwise G) (f := fun v => degree G v - 2)
  rw [parts_cover] at hd
  calc
    _ ≤ ∑ K ∈ parts G, (heads G p O K).card := card_biUnion_le
    _ ≤ ∑ K ∈ parts G, (1 + 2 * ∑ v ∈ K, (degree G v - 2)) :=
      sum_le_sum fun _ hk => head_count hf ho hp hk
    _ = _ := by
      simp only [id_eq] at hd
      rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,← hd,branching]

end MAP.Segment
