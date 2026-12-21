/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevExchangeCharge
public import MAP.EndpointCharge

/-!
# Flexibility by exchange in the sink

The fixed matching selects the sink. For every separator vertex in
the sink the same new adjacency completes a matching missing that
vertex. The ordinary run and cut bounds then give the LP guarantee.
-/

@[expose] public section
namespace MAP.RevExchange

open Finset MAP.Separator MAP.Matching MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai

section Step

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {M : Finset (Sym2 V)} {r u z : V}
    {D : Finset (Finset V)} {F K : Finset V}

/-- Keep the matching missing z off W. Inside W use the sink
exchange to leave one chosen vertex a and the mate u exposed.
The new edge uz joins the two matchings. -/
theorem expose (hM : IsEdgeMatching G M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hc : ChargeSet G M r D F)
    (hx : Exchanges (neighborhood G) F (confined D (neighborhood G) F))
    (hK : K ∈ confined D (neighborhood G) F) (hu : u ∈ K)
    (hz : z ∈ gallaiD G) (hzout : z ∉ (confined D (neighborhood G) F).biUnion id)
    (h : G ≤ G') (hedge : G'.Adj u z) : F ⊆ gallaiD G' := by
  let H := confined D (neighborhood G) F
  let W := F ∪ H.biUnion id
  have hh : H ⊆ inducedCompFinsets G (gallaiD G) :=
    (filter_subset _ _).trans hc.components
  have hp : (H : Set (Finset V)).PairwiseDisjoint id :=
    fun _ ha _ hb hne => Gallai.pairwise_components G _ (hh ha) (hh hb) hne
  have hd : Disjoint F (H.biUnion id) := by
    apply disjoint_left.mpr
    intro x hxf hxh
    obtain ⟨L,hL,hxL⟩ := mem_biUnion.mp hxh
    exact disjoint_left.mp hc.fresh ((mem_inducedCompFinsets_props G _ (hh hL)).subset hxL) hxf
  have hfc (L) (hL : L ∈ H) : IsFactorCritical (G.induce (L : Set V)) :=
    ((edmonds_gallai_decomposition G).2.1 L (hh hL)).1
  have hzW : z ∉ W := fun hw => (mem_union.mp hw).elim (disjoint_left.mp hc.fresh hz) hzout
  have huH : u ∈ H.biUnion id := mem_biUnion.mpr ⟨K,hK,hu⟩
  obtain ⟨N,hN,hzn⟩ := (mem_gallaiD_iff G z).mp hz
  have hn : 2 * N.card + 1 = Fintype.card V := by
    rw [hN.2,← (near_perfect_edge_max hM hone).2]
    exact hone
  obtain ⟨_,_,hclosed⟩ := gallai_confined_assignment hN.1 hn hzn hh
    (fun L hL hzL => hzout (mem_biUnion.mpr ⟨L,hL,hzL⟩)) hc.tight.ge confined_exits
  obtain ⟨Q,hQ,hout⟩ := restrict_complement hN.1 hclosed
  rw [covered_erase hN.1 hn hzn] at hout
  intro a ha
  have hne : a ≠ u := fun e => disjoint_left.mp hd (e ▸ ha) huH
  obtain ⟨P,hP,hpin⟩ := inside hp hd hfc hx ha hK hu
  exact join_exposure hP hQ hpin hout (mem_union_left _ ha) (mem_union_right _ huH)
    hzW hne h hedge

/-- An outside neighbor z exists because an exposable component of H
may be omitted by a maximum matching. The fixed mate of b lies in H,
so the adjacency uz is new. -/
theorem choose_exposure (hM : IsEdgeMatching G M)
    (hone : 2 * M.card + 1 = Fintype.card V)
    (hc : ChargeSet G M r D F)
    (hx : Exchanges (neighborhood G) F (confined D (neighborhood G) F)) :
    ∃ b ∈ F, ∃ u z, s(b,u) ∈ M ∧ u ∈ (confined D (neighborhood G) F).biUnion id ∧
      G.Adj b z ∧ ¬ G.Adj u z ∧ z ∈ gallaiD G ∧
      z ∉ (confined D (neighborhood G) F).biUnion id ∧
      ∀ (J : SimpleGraph V) [DecidableRel J.Adj], G ≤ J → J.Adj u z → F ⊆ gallaiD J := by
  let H := confined D (neighborhood G) F
  have hh : H ⊆ inducedCompFinsets G (gallaiD G) :=
    (filter_subset _ _).trans hc.components
  have hne : H.Nonempty := card_pos.mp (hc.tight.symm ▸ card_pos.mpr hc.minimal.nonempty)
  obtain ⟨b,hb,L,hL,hout,z,hz,hbz⟩ :=
    gallai_outside_neighbor hM hone hc.separator hh hne hc.tight.le
  obtain ⟨f,hf⟩ := hc.assignment
  obtain ⟨u,hu,hbu⟩ := hf ⟨b,hb⟩
  have hK := (f ⟨b,hb⟩).property
  have hzD := (mem_inducedCompFinsets_props G _ hL).subset hz
  have hzout : z ∉ H.biUnion id := by
    intro hz'
    obtain ⟨K,hK',hzK⟩ := mem_biUnion.mp hz'
    have hne' : L ≠ K := fun e => hout (e ▸ hK')
    exact disjoint_left.mp (Gallai.pairwise_components G _ hL (hh hK') hne') hz hzK
  have hnot : ¬ G.Adj u z := fun h =>
    hzout (mem_biUnion.mpr ⟨_,hK,(mem_inducedCompFinsets_props G _ (hh hK)).closed u hu z hzD h⟩)
  exact ⟨b,hb,u,z,hbu,mem_biUnion.mpr ⟨_,hK,hu⟩,hbz,hnot,hzD,hzout,
    fun _ _ h hnew => expose hM hone hc hx hK hu hzD hzout h hnew⟩

end Step

section Run

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : Finset I → SimpleGraph V} [∀ S, DecidableRel (G S).Adj]
    {M : Finset (Sym2 V)} {r : V} {S : Finset I}

/-- One step, using the sink of the current assignment. -/
theorem step_exists (hmono : Monotone G) (conn : (G ∅).Connected)
    (hM : IsEdgeMatching (G ∅) M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hm : r ∉ matchedFinset M) (hop : SuppliesEdge G M r)
    (hn : ¬ IsFactorCritical (G S)) : ∃ j D F, Step G M r S j D F := by
  have hle : G ∅ ≤ G S := hmono (empty_subset _)
  have hMs := edge_matching_mono hle hM
  obtain ⟨D,F,hc,hx⟩ := RevExchange.charge_set_exists (conn.mono hle) hn hMs hone hm
  obtain ⟨b,hb,u,z,hbu,hu,hbz,huz,hz,hout,hnew⟩ := RevExchange.choose_exposure hMs hone hc hx
  obtain ⟨j,hj⟩ := hop S D F hc b hb u z hbu hu hbz huz hz hout
  have hnext : G S ≤ G (insert j S) := hmono (subset_insert _ _)
  refine ⟨j,D,F,hc,?_,union_subset (gallaiD_mono_near hnext hMs hone) (hnew _ hnext hj)⟩
  intro h
  rw [insert_eq_of_mem h] at hj
  exact huz hj

/-- Each new flag strictly decreases the number of unexposable vertices. -/
theorem run_exists (hmono : Monotone G) (conn : (G ∅).Connected)
    (hM : IsEdgeMatching (G ∅) M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hm : r ∉ matchedFinset M) (hop : SuppliesEdge G M r) (S : Finset I) :
    ∃ T, Run G M r S T := by
  by_cases hn : IsFactorCritical (G S)
  · exact ⟨S,.finish S hn⟩
  obtain ⟨j,D,F,hs⟩ := RevExchange.step_exists hmono conn hM hone hm hop hn
  obtain ⟨T,ht⟩ := RevExchange.run_exists hmono conn hM hone hm hop (insert j S)
  exact ⟨T,.next hs ht⟩
termination_by Fintype.card V - (gallaiD (G S)).card
decreasing_by
  have := hs.progress
  have := card_le_univ (gallaiD (G (insert j S)))
  omega

/-- The run is chosen before the weights. The charged sets are
disjoint because the newly exposed vertices stay exposed. -/
theorem flexibility (hmono : Monotone G) (conn : (G ∅).Connected)
    (hM : IsEdgeMatching (G ∅) M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hm : r ∉ matchedFinset M) (hop : SuppliesEdge G M r) :
    ∃ T, Run G M r ∅ T ∧ IsFactorCritical (G T) ∧ T.card + 1 ≤ Fintype.card V ∧
      ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
        (∀ S D F, ChargeSet (G S) M r D F → 2 ≤ ∑ v ∈ F, w v) →
        2 * (T.card : ℝ) ≤ ∑ v, w v := by
  obtain ⟨T,ht⟩ := RevExchange.run_exists hmono conn hM hone hm hop ∅
  refine ⟨T,ht,ht.critical,?_,ht.total_charge⟩
  have hpos := card_pos.mpr (show (gallaiD (G ∅)).Nonempty from
    ⟨r,(mem_gallaiD_iff _ r).mpr ⟨M,near_perfect_edge_max hM hone,hm⟩⟩)
  have hs := ht.size
  rw [card_empty] at hs
  have hmax := card_le_univ (gallaiD (G T))
  omega

end Run

open MAP.Endpoint

/-- The endpoint graph and the original projected cut labels give the
flexibility bound simultaneously for every feasible LP vector. -/
theorem prepare_bound {V F E : Type} (G : Network V F E) (A : Finset G.Block)
    [DecidableEq V] [DecidableEq F] [Fintype F] (o : Orientation G)
    [Fintype V] [Fintype E] [DecidableEq E] (ha : A.Nonempty) (hG : G.IsInstance) :
    ∃ T, Run (graph G A hG.2.1 o) (matching G A) none ∅ T ∧
      IsFactorCritical (graph G A hG.2.1 o T) ∧ T.card + 1 ≤ Fintype.card (Point G A) ∧
      ∀ x : E → ℝ, G.LPFeasible x →
        (T.card : ℝ) ≤ (∑ e, x e) - (Fintype.card G.Block : ℝ) := by
  obtain ⟨T,run,hcrit,hsize,_⟩ := RevExchange.flexibility (monotone G A hG.2.1 o)
    (connected G A hG.2.1 o ∅ ha hG.2.2) (matching_ok G A hG.2.1 o ∅)
    (matching_card G A) (matching_misses_root G A) (supplies_edge G A hG.2.1 o)
  exact ⟨T,run,hcrit,hsize,fun _ => run_bound_blocks G A hG.2.1 o ha run hG.1⟩

end MAP.RevExchange
