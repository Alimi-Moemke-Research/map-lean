/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Regions

/-!
# Refinement of a tight sector

Suppose two disjoint tight shores are joined by half the minimum cut capacity.
If a third tight shore crosses the second, orient it to meet the first shore
and leave a vertex outside their union. Intersecting both shores and their
union with this orientation preserves tightness. The two intersections are
therefore still joined by half the minimum cut capacity.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {D C Y : Finset V}

private theorem orient_crossing (hd : D.Nonempty) (hout : (D ∪ C)ᶜ.Nonempty)
    (hy : Tight G w k Y) (hcy : Crossing C Y) :
    ∃ Z, Tight G w k Z ∧ Crossing C Z ∧ (D ∩ Z).Nonempty ∧ D ∪ C ∪ Z ≠ univ := by
  by_cases hi : (D ∩ Y).Nonempty
  · by_cases hu : D ∪ C ∪ Y = univ
    · obtain ⟨a,ha⟩ := hcy.2.2.2
      obtain ⟨b,hb⟩ := hout
      have ha' : a ∈ D ∪ C ∪ Y := hu.symm ▸ mem_univ a
      have hb' : b ∈ D ∪ C ∪ Y := hu.symm ▸ mem_univ b
      refine ⟨Yᶜ, hy.compl, hcy.compl_right, ⟨a, ?_⟩, ?_⟩
      · simp only [mem_compl,mem_inter,mem_union] at ha ha' ⊢
        grind
      intro he
      have hb'' : b ∈ D ∪ C ∪ Yᶜ := he.symm ▸ mem_univ b
      simp only [mem_compl,mem_union] at hb hb' hb''
      grind
    exact ⟨Y,hy,hcy,hi,hu⟩
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := hcy.2.2.1
  refine ⟨Yᶜ, hy.compl, hcy.compl_right,
    ⟨a,mem_inter.mpr ⟨ha,mem_compl.mpr fun haY => hi ⟨a,mem_inter.mpr ⟨ha,haY⟩⟩⟩⟩, ?_⟩
  intro he
  have hb' : b ∈ D ∪ C ∪ Yᶜ := he.symm ▸ mem_univ b
  apply hi
  refine ⟨b,?_⟩
  simp only [mem_union,mem_inter,mem_compl,mem_sdiff] at hb hb' ⊢
  grind

/-- Refinement across one tight cut preserves the full capacity to the first shore. -/
theorem refine_crossing (hs : Safe G w k) (hk : 2 ∣ k)
    (hd : Tight G w k D) (hc : Tight G w k C) (hdis : Disjoint D C)
    (hhalf : between G w D C = k / 2) (hout : (D ∪ C)ᶜ.Nonempty)
    (hy : Tight G w k Y) (hcy : Crossing C Y) :
    ∃ B ⊂ C, Tight G w k B ∧ between G w D B = k / 2 := by
  have hdc : Tight G w k (D ∪ C) := by
    refine ⟨⟨hd.1.1.mono subset_union_left, ?_⟩, ?_⟩
    · obtain ⟨a,ha⟩ := hout
      exact fun he => mem_compl.mp ha (he.symm ▸ mem_univ a)
    have he := cap_split G w hdis
    rw [hd.2,hc.2,hhalf] at he
    omega
  obtain ⟨Z,hz,hcz,hi,hu⟩ := orient_crossing hd.1.1 hout hy hcy
  have hdz := hd.inter hz hs hi (by
    intro he
    exact hu (eq_univ_of_forall (fun a =>
      union_subset_union subset_union_left (Finset.Subset.refl Z) (he.symm ▸ mem_univ a))))
  have hb := hc.inter hz hs hcz.2.1 hcz.union_ne_univ
  have hu' := hdc.inter hz hs
    (hi.mono (inter_subset_inter subset_union_left (Finset.Subset.refl Z))) hu
  rw [union_inter_distrib_right] at hu'
  have he := cap_split G w
    ((hdis.mono_left (inter_subset_left (s₂ := Z))).mono_right (inter_subset_left (s₂ := Z)))
  rw [hdz.2,hb.2,hu'.2] at he
  refine ⟨C ∩ Z, ⟨inter_subset_left, ?_⟩, hb, ?_⟩
  · obtain ⟨a,ha⟩ := hcz.1
    exact fun h => (mem_sdiff.mp ha).2 (mem_inter.mp (h (mem_sdiff.mp ha).1)).2
  have hl := between_mono G w (inter_subset_left (s₁ := D) (s₂ := Z))
    (Finset.Subset.refl (C ∩ Z))
  have hr := between_mono G w (Finset.Subset.refl D) (inter_subset_left (s₁ := C) (s₂ := Z))
  omega

/-- An uncrossed tight subset of the second shore retains all capacity to the first. -/
theorem refine_sector (hs : Safe G w k) (hk : 2 ∣ k)
    (hd : Tight G w k D) (hc : Tight G w k C) (hdis : Disjoint D C)
    (hhalf : between G w D C = k / 2) (hout : (D ∪ C)ᶜ.Nonempty) :
    ∃ T ⊆ C, Tight G w k T ∧ Uncrossed G w k T ∧ between G w D T = k / 2 := by
  classical
  let L := C.powerset.filter fun T => Tight G w k T ∧ between G w D T = k / 2
  have hL : L.Nonempty :=
    ⟨C,mem_filter.mpr ⟨mem_powerset.mpr (Finset.Subset.refl C),hc,hhalf⟩⟩
  obtain ⟨T,ht,hmin⟩ := exists_min_image L card hL
  obtain ⟨htC,ht,hcap⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp htC
  refine ⟨T,hsub,ht,?_,hcap⟩
  intro Y hy hty
  have hout' : (D ∪ T)ᶜ.Nonempty := by
    obtain ⟨a,ha⟩ := hout
    exact ⟨a,mem_compl.mpr (fun h => mem_compl.mp ha
      (union_subset_union (Finset.Subset.refl D) hsub h))⟩
  obtain ⟨B,hbt,hb,he⟩ := refine_crossing hs hk hd ht (hdis.mono_right hsub)
    hcap hout' hy hty
  have hbL : B ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (hbt.1.trans hsub),hb,he⟩
  exact (card_lt_card hbt).not_ge (hmin B hbL)

end MAP.EvenCuts
