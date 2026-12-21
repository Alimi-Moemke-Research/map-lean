/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SplitBackend
public import MAP.EarToMatching
public import MAP.ClassEar
import MAP.Induced
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Testing a prescribed pair of contacts

The test keeps the two original paid keys separate, including when
the rows are parallel. A successful perfect matching query supplies
both an alternating path and the actual edge list used to trace it.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Endpoint MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

/-- Require two distinct contacts and a perfect matching of the split graph. -/
def pairTest (I : Input) (A S : List ℕ) (e f : ℕ) : Bool :=
  decide (e ≠ f) && (splitGraph I A S e f).decidePerfectMatching

@[fun_prop] theorem pairTest_polytime :
    ComputableInPolyTime (fun x : SplitInput => pairTest x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)
      encSplitInput encBool := by
  have hp := Cslib.Complexity.Graph.computableInPolyTime_decidePerfectMatching.comp
    splitGraph_polytime
  have hk := ComputableInPolyTime.snd encEndpointInput (encProd encNat encNat)
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_ne hk.fst' hk.snd') hp

section Decode

variable {V : Type*} [Fintype V] [DecidableEq V]
    {J : SimpleGraph V} [DecidableRel J.Adj]
    (H : Cslib.Complexity.Graph) (iso : J ≃g H.induced)

/-- Pull the returned matching back along the vertex numbering.
Membership uses the actual list of original pairs, in either orientation. -/
theorem decode_perfect (hs : H.decidePerfectMatching = true) :
    ∃ P, IsEdgeMatching J P ∧ matchedFinset P = univ ∧
      ∀ a b, s(a,b) ∈ P ↔
        ((iso a).val,(iso b).val) ∈ H.maximumMatching ∨
        ((iso b).val,(iso a).val) ∈ H.maximumMatching := by
  have span := (Cslib.Complexity.Graph.maximumMatchingSubgraph_isSpanning_iff H).mpr
    ((Cslib.Complexity.Graph.decidePerfectMatching_eq_true H).mp hs)
  have hc : matchedFinset (edges H.maximumMatchingSubgraph) = univ := by
    refine eq_univ_of_forall fun v => ?_
    obtain ⟨w,hw,_⟩ :=
      (Cslib.Complexity.Graph.maximumMatchingSubgraph_isMaximumMatching H).isMatching (span v)
    exact mem_filter.mpr ⟨mem_univ _,s(v,w),mem_edges.mpr hw,Sym2.mem_mk_left ..⟩
  let i := iso.toEquiv.toEmbedding
  have hall : univ.map i = univ := by
    refine eq_univ_of_forall fun v => ?_
    obtain ⟨u,rfl⟩ := iso.surjective v
    exact mem_map.mpr ⟨u,mem_univ _,rfl⟩
  obtain ⟨P,hP⟩ := exists_map_of_matched_subset i
    (C := edges H.maximumMatchingSubgraph) (by rw [hall]; exact subset_univ _)
  have hadj (a b : V) : J.Adj a b ↔ H.induced.Adj (i a) (i b) := iso.map_rel_iff.symm
  refine ⟨P,(matching_map_iff i hadj).mp ?_,?_,?_⟩
  · rw [hP]
    exact (solver_edges H).1
  · apply map_injective i
    rw [← matched_map,hP,hc,hall]
  · intro a b
    rw [← mem_map' i.sym2Map,hP]
    exact (mem_edges (M := H.maximumMatchingSubgraph) (e := s(iso a,iso b))).trans
      (Cslib.Complexity.Graph.maximumMatchingSubgraph_adj_iff H _ _)

/-- The decision bit is exact on the abstract graph, even with repeated
vertex declarations in the input. -/
theorem decidePerfectMatching_iff (iso : J ≃g H.induced) :
    H.decidePerfectMatching = true ↔ Matchable J univ := by
  constructor
  · intro hs
    obtain ⟨P,hP,hc,_⟩ := decode_perfect H iso hs
    exact ⟨P,hP,hc⟩
  rintro ⟨P,hP,hc⟩
  let i := iso.toEquiv.toEmbedding
  have hadj (a b : V) : J.Adj a b ↔ H.induced.Adj (i a) (i b) := iso.map_rel_iff.symm
  have hm := (matching_map_iff i hadj).mpr hP
  apply (Cslib.Complexity.Graph.decidePerfectMatching_eq_true H).mpr
  refine ⟨asSubgraph hm,asSubgraph_matching hm,fun v => ?_⟩
  change v ∈ matchedFinset (P.map i.sym2Map)
  rw [matched_map,hc]
  obtain ⟨u,rfl⟩ := iso.surjective v
  exact mem_map.mpr ⟨u,mem_univ _,rfl⟩

end Decode

variable (I : Input) (A S : List ℕ) (h : Valid I) (hm : (network I h).FreeMatching)
    (e f : Entry I.2.2)

-- Endpoints are options of pairs of subtypes of a sum of table subtypes.
set_option synthInstance.maxSize 512

/-- The matching in a successful test, with the exact edge membership
equivalence needed to trace it on the encoded vertex list. -/
theorem pairTest_matching (ht : pairTest I A S e.val.1 f.val.1 = true) :
    ∃ P, IsEdgeMatching (labelGraph I A S h hm e f) P ∧ matchedFinset P = univ ∧
      ∀ a b, s(a,b) ∈ P ↔
        ((splitEquiv I A h hm a).val,(splitEquiv I A h hm b).val) ∈
          (splitGraph I A S e.val.1 f.val.1).maximumMatching ∨
        ((splitEquiv I A h hm b).val,(splitEquiv I A h hm a).val) ∈
          (splitGraph I A S e.val.1 f.val.1).maximumMatching := by
  rw [pairTest,Bool.and_eq_true] at ht
  exact decode_perfect _ (splitIso I A S h hm e f) ht.2

/-- The test distinguishes paid labels, regardless of parallel endpoints. -/
theorem pairTest_distinct (ht : pairTest I A S e.val.1 f.val.1 = true) : e ≠ f := by
  rw [pairTest,Bool.and_eq_true,decide_eq_true_eq] at ht
  rintro rfl
  exact ht.1 rfl

/-- A pair of distinct contacts passes exactly when an alternating
path uses the first to leave the root and the second to return. -/
theorem pairTest_iff (hne : e ≠ f) :
    pairTest I A S e.val.1 f.val.1 = true ↔
      ∃ (x : EndpointPoint I A h) (l : List (EndpointPoint I A h))
        (N : Finset (Sym2 (EndpointPoint I A h))),
        (x :: l).Nodup ∧ none ∉ x :: l ∧
        IsEdgeMatching (graph (network I h) (decodeBlocks I A h) hm
          (rowOrientation I h hm) (selection I.2.1 S)) N ∧
        AlternatingPairs (matching (network I h) (decodeBlocks I A h)) N none (x :: l) ∧
        Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
          (selection I.2.1 S) none x e ∧
        Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
          (selection I.2.1 S) ((x :: l).getLast (List.cons_ne_nil _ _)) none f := by
  have hk : e.val.1 ≠ f.val.1 := (key_injective h.2).ne hne
  rw [pairTest,Bool.and_eq_true,decide_eq_true_eq,and_iff_right hk]
  refine (decidePerfectMatching_iff _ (splitIso I A S h hm e f)).trans ?_
  have hM := matching_ok (network I h) (decodeBlocks I A h) hm
    (rowOrientation I h hm) (selection I.2.1 S)
  have he := split_path_iff hM (matching_coverage _ _)
    (fun p q hp hq => (labelGraph_internal I A S h hm e f p q hp hq).mpr)
    (labelGraph_no_root I A S h hm e f) (labelGraph_project I A S h hm e f)
  refine he.trans ?_
  constructor
  · rintro ⟨x,l,N,hx,hnd,hr,hn,hp,hz⟩
    exact ⟨x,l,N,hnd,hr,hn,hp,(labelGraph_new I A S h hm e f x).mp hx,
      ((labelGraph_root I A S h hm e f _).mp hz.symm).symm⟩
  · rintro ⟨x,l,N,hnd,hr,hn,hp,hx,hz⟩
    exact ⟨x,l,N,(labelGraph_new I A S h hm e f x).mpr hx,hnd,hr,hn,hp,
      ((labelGraph_root I A S h hm e f _).mpr hz.symm).symm⟩

end MAP.Backend
