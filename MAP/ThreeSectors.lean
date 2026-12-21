/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SectorRefine
public import MAP.BoundaryPairs
public import MAP.DoubleCut

/-!
# Three tight sectors for the crossing case

The two pieces of the minimal tight shore contain no internal candidate.
Refining the adjacent sector to an uncrossed tight shore excludes internal
candidates there as well, by minimality of the surrounding uncrossed region.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset Cslib.Multigraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {R S U : Finset V}

omit [Fintype V] in
private theorem internal_boundary (hi : Internal G w S)
    (ha : ¬ Internal G w (S \ U)) (hd : ¬ Internal G w (S ∩ U)) :
    ∃ e ∈ candidates w, e ∈ links G (S \ U) (S ∩ U) := by
  obtain ⟨e,he,a,haS,b,hbS,hab⟩ := hi
  refine ⟨e,he,(mem_links G).mpr ?_⟩
  by_cases hau : a ∈ U
  · have hbn : b ∉ U := fun hbu => hd ⟨e,he,a,mem_inter.mpr ⟨haS,hau⟩,
      b,mem_inter.mpr ⟨hbS,hbu⟩,hab⟩
    exact ⟨b,mem_sdiff.mpr ⟨hbS,hbn⟩,a,mem_inter.mpr ⟨haS,hau⟩,hab.trans Sym2.eq_swap⟩
  have hbu : b ∈ U := by
    by_contra hbn
    exact ha ⟨e,he,a,mem_sdiff.mpr ⟨haS,hau⟩,b,mem_sdiff.mpr ⟨hbS,hbn⟩,hab⟩
  exact ⟨a,mem_sdiff.mpr ⟨haS,hau⟩,b,mem_inter.mpr ⟨hbS,hbu⟩,hab⟩

/-- Two nested minimality choices and a crossing yield three consecutive
tight sectors, with a candidate joining the first two. -/
theorem three_sectors (hs : Safe G w k) (hk : 4 ∣ k) (hsr : S ⊆ R) (hur : U ⊆ R)
    (hS : Tight G w k S) (hU : Tight G w k U) (hc : Crossing S U)
    (hmin : ∀ T, T ⊂ S → Tight G w k T → ¬ Internal G w T) (hi : Internal G w S)
    (hreg : ∀ T, T ⊂ R → Tight G w k T → Uncrossed G w k T → ¬ Internal G w T) :
    ∃ A D C e, Tight G w k A ∧ Tight G w k D ∧ Tight G w k C ∧
      ¬ Internal G w A ∧ ¬ Internal G w D ∧ ¬ Internal G w C ∧
      Disjoint A D ∧ Disjoint D C ∧ Disjoint A C ∧
      between G w A D = k / 2 ∧ between G w D C = k / 2 ∧
      e ∈ candidates w ∧ e ∈ links G A D := by
  have ha := hc.tight_sdiff hs hS hU
  have hd := hc.tight_inter hs hS hU
  have hb := hc.symm.tight_sdiff hs hU hS
  obtain ⟨hl,hr,_⟩ := hc.sides hs hS hU
  obtain ⟨a,haS,haU⟩ := hc.1.imp (fun _ => mem_sdiff.mp)
  obtain ⟨d,hdS,hdU⟩ := hc.2.1.imp (fun _ => mem_inter.mp)
  have hna := hmin _ ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hdS)).2 hdU⟩ ha
  have hnd := hmin _ ⟨inter_subset_left,fun h => haU (mem_inter.mp (h haS)).2⟩ hd
  obtain ⟨e,he,hel⟩ := internal_boundary hi hna hnd
  have hdb : Disjoint (S ∩ U) (U \ S) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).1
  have hout : ((S ∩ U) ∪ (U \ S))ᶜ.Nonempty :=
    ⟨a,mem_compl.mpr (fun h => haU ((mem_union.mp h).elim
      (fun hi => (mem_inter.mp hi).2) (fun hb => (mem_sdiff.mp hb).1)))⟩
  obtain ⟨C,hcb,ht,hu,hhalf⟩ := refine_sector hs (by omega) hd hb hdb hr hout
  have hcr : C ⊂ R := ⟨hcb.trans (sdiff_subset.trans hur),
    fun h => (mem_sdiff.mp (hcb (h (hsr haS)))).2 haS⟩
  refine ⟨S \ U,S ∩ U,C,e,ha,hd,ht,hna,hnd,hreg C hcr ht hu,?_,hdb.mono_right hcb,
    ?_,hl,hhalf,he,hel⟩
  · exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (hcb h')).2 (mem_sdiff.mp h).1

/-- If a cut splits both outer sectors, the two deleted labels have
an endpoint in the middle sector. The internal capacity of each outer
sector is therefore preserved. -/
theorem outer_split_after_change [DecidableEq E] {A D C T : Finset V} {e q : E}
    (hs : Safe G w k) (hA : Tight G w k A) (hC : Tight G w k C)
    (had : Disjoint A D) (hdc : Disjoint D C) (hac : Disjoint A C)
    (he : e ∈ links G A D) (hq : q ∈ links G D C)
    (hta : Splits T A) (htc : Splits T C) (U : Finset E) :
    k ≤ cap G (change w {e,q} U) T := by
  have hcut : {e,q} ⊆ edgeCut G D := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨boundary_cut had he,boundary_cut hdc.symm (by rwa [links_comm])⟩
  have hout {X : Finset V} (hx : Disjoint D X) : Disjoint {e,q} (links G X X) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    obtain ⟨a,ha,b,hb,hab⟩ := (mem_links G).mp hi'
    rcases (mem_cut_of_eq hab).mp (hcut hi) with h | h
    · exact disjoint_left.mp hx h.1 ha
    exact disjoint_left.mp hx h.1 hb
  exact two_split_after_change hs hA hC hac hta htc (hout had.symm) (hout hdc) U

end MAP.EvenCuts
