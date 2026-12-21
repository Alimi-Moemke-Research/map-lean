/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EndpointBackend
public import FlexLoop
public import MAP.EndpointCharge

/-!
# Polynomial-time flexibility flags for the labelled endpoint graph

Renumbering the vertices transports every charged step of the computed
run. The same run therefore certifies the cost bound for all feasible
LP vectors, without using any weights in the algorithm.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Separator MAP.Matching MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

namespace Renumber

variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : V ≃ W) (adj : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b))

include adj

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [DecidableRel G.Adj] [DecidableRel H.Adj] in
private theorem reverse_adj (x y : W) : H.Adj x y ↔ G.Adj (e.symm x) (e.symm y) := by
  rw [adj,e.apply_symm_apply,e.apply_symm_apply]

/-- Every deletion witness is carried along by an isomorphism. -/
theorem critical (hc : IsFactorCritical G) : IsFactorCritical H := by
  obtain ⟨hne,h⟩ := (factorCritical_iff G).mp hc
  refine (factorCritical_iff H).mpr ⟨hne.map e,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  have he := (exists_matching_map_iff e.toEmbedding adj (univ.erase x)).mp (h x)
  rw [map_erase,map_univ_equiv] at he
  exact he

private theorem preserves_exposure (v : V) (hv : v ∈ gallaiD G) :
    e v ∈ gallaiD H := by
  obtain ⟨M,hM,hv⟩ := (mem_gallaiD_iff G v).mp hv
  have he := (maxOn_map_iff e.toEmbedding adj).mpr hM
  rw [map_univ_equiv] at he
  refine (mem_gallaiD_iff H (e v)).mpr ⟨M.map e.toEmbedding.sym2Map,
    ⟨he.1,le_antisymm (matching_card_le_max H he.1) ?_⟩,?_⟩
  · obtain ⟨N,hN⟩ := exists_isMaxEdgeMatching H
    rw [← hN.2]
    exact he.2.2 N hN.1 (subset_univ _)
  · rw [matched_map]
    exact fun h => hv ((mem_map' _).mp h)

/-- The exposable set commutes with renumbering. -/
theorem gallaiD_map : (gallaiD G).map e.toEmbedding = gallaiD H := by
  ext y
  rw [mem_map_equiv]
  exact ⟨fun h => by simpa only [e.apply_symm_apply] using
    preserves_exposure e adj (e.symm y) h,
    preserves_exposure e.symm (reverse_adj e adj) y⟩

private theorem neighborhood_map (L : Finset V) :
    (neighborhood G L).map e.toEmbedding = neighborhood H (L.map e.toEmbedding) := by
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [mem_map_equiv,e.symm_apply_apply,mem_neighborhood,mem_neighborhood,
    mem_map_equiv,e.symm_apply_apply]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨v,hv,hxv⟩
    exact ⟨e v,(mem_map' _).mpr hv,(adj _ _).mp hxv⟩
  · rintro ⟨z,hz,hxz⟩
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    exact ⟨v,hv,(adj _ _).mpr hxz⟩

private theorem gallaiA_map : (gallaiA G).map e.toEmbedding = gallaiA H := by
  have eqA {U : Type} [Fintype U] [DecidableEq U] (J : SimpleGraph U) [DecidableRel J.Adj] :
      gallaiA J = neighborhood J (gallaiD J) := by
    ext x
    simp [gallaiA]
  rw [eqA,eqA,neighborhood_map e adj,gallaiD_map e adj]

omit [Fintype V] [Fintype W] in
private theorem iter_map (S : Finset V) (n : ℕ) (L : Finset V) :
    (iterInducedNbh G S n L).map e.toEmbedding =
      iterInducedNbh H (S.map e.toEmbedding) n (L.map e.toEmbedding) := by
  induction n generalizing L with
  | zero => rfl
  | succ n ih =>
    rw [iterInducedNbh,iterInducedNbh,ih,map_union]
    congr 2
    ext w
    obtain ⟨v,rfl⟩ := e.surjective w
    rw [mem_map_equiv,e.symm_apply_apply,mem_biUnion,mem_biUnion]
    constructor
    · rintro ⟨u,hu,hv⟩
      obtain ⟨hs,hg⟩ := mem_filter.mp hv
      exact ⟨e u,(mem_map' _).mpr hu,mem_filter.mpr ⟨(mem_map' _).mpr hs,(adj _ _).mp hg⟩⟩
    · rintro ⟨z,hz,hv⟩
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
      obtain ⟨hs,hh⟩ := mem_filter.mp hv
      exact ⟨u,hu,mem_filter.mpr ⟨(mem_map' _).mp hs,(adj _ _).mpr hh⟩⟩

private theorem component_map {L : Finset V} (hL : L ∈ inducedCompFinsets G (gallaiD G)) :
    L.map e.toEmbedding ∈ inducedCompFinsets H (gallaiD H) := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hL
  rw [← gallaiD_map e adj]
  exact mem_image.mpr ⟨e v,(mem_map' _).mpr hv,by
    rw [card_map,iter_map e adj,map_singleton]; rfl⟩

variable (D : Finset (Finset V)) (F : Finset V)

private theorem confined_card_map :
    (confined (D.image (Finset.map e.toEmbedding)) (neighborhood H) (F.map e.toEmbedding)).card =
      (confined D (neighborhood G) F).card := by
  rw [confined,filter_image,card_image_of_injective _ (map_injective _)]
  congr 1
  apply filter_congr
  intro L _
  rw [← neighborhood_map e adj,map_subset_map]

private theorem minimal_map (hm : Minimal D (neighborhood G) F) :
    Minimal (D.image (Finset.map e.toEmbedding)) (neighborhood H) (F.map e.toEmbedding) := by
  refine ⟨hm.nonempty.map,?_,?_⟩
  · rw [confined_card_map e adj,card_map]
    exact hm.large
  · intro X hX hlt
    obtain ⟨Y,hy,rfl⟩ := subset_map_iff.mp hlt.1
    have hne : Y.Nonempty := by
      rwa [← card_pos,← card_map e.toEmbedding,card_pos]
    have hss : Y ⊂ F := ⟨hy,fun h => hlt.2 (map_subset_map.mpr h)⟩
    rw [confined_card_map e adj,card_map]
    exact hm.smaller Y hne hss

variable {D F}

/-- A charged set is carried by the isomorphism. The assignment and
closure clauses follow afresh from any fixed matching missing the
corresponding root in H. -/
theorem charge {M : Finset (Sym2 V)} {N : Finset (Sym2 W)} {r : V}
    (hN : IsEdgeMatching H N) (hone : 2 * N.card + 1 = Fintype.card W)
    (hr : e r ∉ matchedFinset N) (hc : ChargeSet G M r D F) :
    ChargeSet H N (e r) (D.image (Finset.map e.toEmbedding)) (F.map e.toEmbedding) := by
  let D' := D.image (Finset.map e.toEmbedding)
  let F' := F.map e.toEmbedding
  have hd : D' ⊆ inducedCompFinsets H (gallaiD H) := by
    intro K hK
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hK
    exact component_map e adj (hc.components hL)
  have he (K) (hK : K ∈ D') : e r ∉ K := by
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hK
    exact fun h => hc.avoids L hL ((mem_map' _).mp h)
  have hm := minimal_map e adj D F hc.minimal
  have hh : confined D' (neighborhood H) F' ⊆ inducedCompFinsets H (gallaiD H) :=
    (filter_subset _ _).trans hd
  obtain ⟨heq,ha,hclosed⟩ := gallai_confined_assignment hN hone hr hh
    (fun K hK => he K (mem_filter.mp hK).1) hm.large confined_exits
  refine ⟨fun h => hc.not_critical (critical e.symm (reverse_adj e adj) h),hd,he,?_,hm,?_,?_,
    heq,ha,hclosed⟩
  · rw [← gallaiA_map e adj]
    exact map_subset_map.mpr hc.separator
  · rw [← gallaiA_map e adj,card_map,card_image_of_injective _ (map_injective _),hc.count]
  · intro K hK
    obtain ⟨L,hL,rfl⟩ := mem_image.mp hK
    rw [← neighborhood_map e adj]
    exact (hc.neighbors L hL).map

omit adj

variable {I : Type} [DecidableEq I] {J : Finset I → SimpleGraph V}
    {K : Finset I → SimpleGraph W} [∀ S, DecidableRel (J S).Adj] [∀ S, DecidableRel (K S).Adj]

/-- Every step transports to the same flag change with the same
charged vertices, in the new numbering. -/
theorem run (ha : ∀ S a b, (J S).Adj a b ↔ (K S).Adj (e a) (e b))
    {M : Finset (Sym2 V)} {N : Finset (Sym2 W)} {r : V} {s : W}
    (he : e r = s) (hN : ∀ U, IsEdgeMatching (K U) N)
    (hone : 2 * N.card + 1 = Fintype.card W) (hr : s ∉ matchedFinset N)
    {S T : Finset I} (h : Run J M r S T) : Run K N s S T := by
  subst s
  induction h with
  | finish U h => exact .finish U (critical e (ha U) h)
  | @next U T j D F step _ ih =>
    refine .next ⟨charge e (ha U) (hN U) hone hr step.charge,step.new_flag,?_⟩ ih
    rw [← gallaiD_map e (ha U),← gallaiD_map e (ha (insert j U)),← map_union]
    exact map_subset_map.mpr step.gain

end Renumber

open MAP.Endpoint

variable (I : Input) (A : List ℕ)

/-- Run the bounded flexibility loop at root zero, with the original
free keys as the only possible flags. -/
def endpointFlags : List ℕ :=
  flexLoop (fun x : Input × List ℕ => x.1.2.1.map Prod.fst) (fun _ => 0)
    (fun x => endpointGraph x.1 x.2) (I,A)

@[fun_prop] theorem endpointFlags_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => endpointFlags x.1 x.2)
      (encProd encInput encNames) encNames := by
  apply flexLoop_polytime (fun x : Input × List ℕ => x.1.2.1.map Prod.fst)
    (fun _ => 0) (fun x => endpointGraph x.1 x.2)
  · exact (ComputableInPolyTime.fst encNat (encProd encNat encNat)).map.comp
      (ComputableInPolyTime.fst encInput encNames).snd'.fst'
  · exact ComputableInPolyTime.const 0
  · exact endpointGraph_polytime

theorem endpointFlags_sublist : (endpointFlags I A).Sublist (I.2.1.map Prod.fst) :=
  flexLoop_sublist (fun x : Input × List ℕ => x.1.2.1.map Prod.fst) (fun _ => 0)
    (fun x => endpointGraph x.1 x.2) (I,A)

variable (h : Valid I)

include h in
theorem endpointFlags_nodup : (endpointFlags I A).Nodup :=
  h.1.1.sublist (endpointFlags_sublist I A)

include h in
theorem endpointFlags_card :
    (selection I.2.1 (endpointFlags I A)).card = (endpointFlags I A).length :=
  selection_card h.1 (endpointFlags_nodup I A h) (fun _ hk => (endpointFlags_sublist I A).subset hk)

include h in
theorem selection_flagNames (S : Finset (Entry I.2.1)) :
    selection I.2.1 (flagNames (fun f : Entry I.2.1 => f.val.1) (I.2.1.map Prod.fst) S) = S := by
  ext f
  rw [mem_selection]
  exact mem_flagNames _ _ S f (key_mem f) (key_injective h.1)

-- The endpoint type contains nested subtypes for vertices, labels and inactive blocks.
set_option synthInstance.maxSize 512

/-- The selected free labels end a completed run on the mathematical
endpoint graph with the orientation fixed by the input table. -/
theorem endpointFlags_run (hm : (network I h).FreeMatching)
    (hA : (decodeBlocks I A h).Nonempty) (hfull : (network I h).Feasible univ) :
    Run (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm))
      (matching (network I h) (decodeBlocks I A h)) none ∅
      (selection I.2.1 (endpointFlags I A)) := by
  obtain ⟨T,he,hrun,_⟩ := flexLoop_spec
    (fun x : Input × List ℕ => x.1.2.1.map Prod.fst) (fun _ => 0)
    (fun x => endpointGraph x.1 x.2) (fun f : Entry I.2.1 => f.val.1)
    (endpointEdges I A) (vs := endpointNames I A) ⟨0,root_mem_endpointNames I A⟩ (I,A)
    (fun _ => mem_keys_iff) rfl
    (fun S => by rw [endpointGraph_spec I A _ h,selection_flagNames I h])
    (endpointEdges_mono I A h hm) (endpointFamily_connected I A h hm hA hfull ∅)
    (endpointMatching_ok I A h hm ∅) (endpointMatching_card I A h hm)
    (endpointMatching_root I A h hm) (endpointFamily_supply I A h hm)
  rw [endpointFlags,he,selection_flagNames I h]
  refine Renumber.run (endpointEquiv I A h hm).symm ?_ ?_
    (matching_ok _ _ _ _) (matching_card _ _) (matching_misses_root _ _) hrun
  · intro U x y
    obtain ⟨p,rfl⟩ := (endpointEquiv I A h hm).surjective x
    obtain ⟨q,rfl⟩ := (endpointEquiv I A h hm).surjective y
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact endpointEdges_adj I A h hm U p q
  · exact (endpointEquiv I A h hm).symm_apply_apply none

/-- The computed flags achieve factor-criticality. Their number is
bounded simultaneously for every feasible LP vector. -/
theorem endpointFlags_spec (hA : (decodeBlocks I A h).Nonempty)
    (hG : (network I h).IsInstance) :
    IsFactorCritical (graph (network I h) (decodeBlocks I A h) hG.2.1
      (rowOrientation I h hG.2.1) (selection I.2.1 (endpointFlags I A))) ∧
    ∀ x : Entry I.2.2 → ℝ, (network I h).LPFeasible x →
      ((selection I.2.1 (endpointFlags I A)).card : ℝ) ≤
        (∑ e, x e) - (Fintype.card (network I h).Block : ℝ) := by
  have hr := endpointFlags_run I A h hG.2.1 hA hG.2.2
  exact ⟨hr.critical,fun _ => run_bound_blocks _ _ _ _ hA hr hG.1⟩

/-- The same cost bound on the actual output list, including its encoding order. -/
theorem endpointFlags_length (hA : (decodeBlocks I A h).Nonempty)
    (hG : (network I h).IsInstance) {x : Entry I.2.2 → ℝ}
    (hx : (network I h).LPFeasible x) :
    ((endpointFlags I A).length : ℝ) ≤
      (∑ e, x e) - ((Fintype.card (Vtx I) : ℝ) - (Fintype.card (Entry I.2.1) : ℝ)) := by
  rw [← endpointFlags_card I A h]
  exact run_bound _ _ _ _ hA (endpointFlags_run I A h hG.2.1 hA hG.2.2) hG.1 hx

theorem decodeBlocks_singleton (hm : (network I h).FreeMatching) (b : (network I h).Block) :
    decodeBlocks I [(representative I h b).val] h = {b} := by
  ext c
  rw [mem_decodeBlocks,List.mem_singleton,mem_singleton]
  exact (representative_injective I h hm).eq_iff

/-- Starting with the specified block as the sole active block supplies
the factor-criticality and cost hypotheses of the main augmentation bound. -/
theorem endpointFlags_singleton (hG : (network I h).IsInstance) (r : (network I h).Block) :
    let T := selection I.2.1 (endpointFlags I [(representative I h r).val])
    IsFactorCritical (graph (network I h) {r} hG.2.1 (rowOrientation I h hG.2.1) T) ∧
    ∀ x : Entry I.2.2 → ℝ, (network I h).LPFeasible x →
      (T.card : ℝ) ≤ (∑ e, x e) - (Fintype.card (network I h).Block : ℝ) := by
  have he := decodeBlocks_singleton I h hG.2.1 r
  have hc := endpointFlags_spec I [(representative I h r).val] h
    (by rw [he]; exact singleton_nonempty _) hG
  rw [he] at hc
  exact hc

end MAP.Backend
