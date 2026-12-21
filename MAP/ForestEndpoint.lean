/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestScatter
public import MAP.EndpointCharge
public import MAP.GallaiConnected
public import MAP.ToughGraph

/-!
# The unflagged endpoint graph is factor-critical

A separator in the endpoint graph pulls back to a separator of the
same size. The active blocks witness the root component. The matching
assigns each remaining exposed component a genuine endpoint, even
though the projection may miss some artificial endpoints.
-/

@[expose] public section
namespace MAP.Endpoint

open Finset MAP.Matching MAP.Forest
open Cslib.Combinatorics.HamiltonianAndGallai Cslib.Multigraph

variable {V F E : Type} (G : Network V F E) (A : Finset G.Block)
    [DecidableEq V] [DecidableEq F] [Fintype F] (hm : G.FreeMatching)
    (o : Orientation G) [Fintype V] [Fintype E] [DecidableEq E]

theorem critical_of_scattering (ha : A.Nonempty) (hfull : G.Feasible univ)
    {J : SimpleGraph V} (hj : J ≤ G.fullGraph) (ht : Scattering J) :
    IsFactorCritical (graph G A hm o ∅) := by
  let K := graph G A hm o ∅
  let D := inducedCompFinsets K (gallaiD K)
  let q := project G A hm o
  have hM := matching_ok G A hm o ∅
  have hone := matching_card G A
  have hr := matching_misses_root G A
  by_contra hn
  have hne := Gallai.separator_nonempty K (connected G A hm o ∅ ha hfull) hn hM hone
  have hrD : none ∈ gallaiD K :=
    (mem_gallaiD_iff K none).mpr ⟨_,near_perfect_edge_max hM hone,hr⟩
  let R := iterInducedNbh K (gallaiD K) (gallaiD K).card {none}
  have hR : R ∈ D := mem_image.mpr ⟨none,hrD,rfl⟩
  have hrR : none ∈ R := subset_iterInducedNbh K _ _ _ (mem_singleton_self _)
  obtain ⟨f,hf⟩ := gallai_root_assignment hM hone hR hrR hr
  have hrep (L) (hL : L ∈ D) : ∃ v, q v ∈ L := by
    by_cases h : L = R
    · subst L
      obtain ⟨b,hb⟩ := ha
      obtain ⟨v,hv⟩ := G.blockOf_surjective hm b
      have hv' : q v = none := (project_none G A hm o).mpr (hv.symm ▸ hb)
      exact ⟨v, hv'.symm ▸ hrR⟩
    obtain ⟨p,hp⟩ := f.surjective ⟨L,mem_erase.mpr ⟨h,hL⟩⟩
    obtain ⟨w,hw,he⟩ := hf p
    rw [hp] at hw
    have hg : ¬ flexible G ∅ (tag G A w) := by
      rw [← matching_tag G A he]
      exact separator_inflexible G A hm o p.property
    obtain ⟨v,hv,_⟩ := project_unique G A hm o hg
    exact ⟨v,by change project G A hm o v ∈ L; rw [hv]; exact hw⟩
  have hadj {u v} (h : J.Adj u v) (hne : q u ≠ q v) : K.Adj (q u) (q v) := by
    rcases G.fullGraph_adj_iff.mp (hj h) with ⟨f,he⟩ | ⟨e,he⟩
    · apply project_free G A hm o ∅
      exact toSimpleGraph_adj.mpr ⟨hne,f,by rw [Function.comp_apply,he,Sym2.map_mk]⟩
    · apply project_paid G A hm o ∅
      exact toSimpleGraph_adj.mpr ⟨hne,e,by rw [Function.comp_apply,he,Sym2.map_mk]⟩
  have hcard : D.card ≤ (gallaiA K).card := by
    refine ht.count q _ D hne
      (fun p hp => project_unique G A hm o (separator_inflexible G A hm o hp)) hrep ?_
      (Gallai.pairwise_components K _) ?_
    · intro L hL w hw
      exact disjoint_left.mp (gallai_partition_props K).disjoint_DA
        ((mem_inducedCompFinsets_props K _ hL).subset hw)
    · intro L hL u v hu hv he
      by_contra hn'
      exact hv (Gallai.exits K hL hu hn' (hadj he (fun e => hn' (e ▸ hu))))
  have he : (gallaiA K).card = (D.erase R).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr f
  exact (card_erase_lt_of_mem hR).not_ge (hcard.trans_eq he)

end MAP.Endpoint
