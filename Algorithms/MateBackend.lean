/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpansionBackend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Computing the mate of a representative

The matching query isolates the chosen root. A scan of the declared
vertices then recovers each mate. Both orientations of a returned edge
are accepted. On a factor-critical graph the query covers every other
representative, so the default value is never used there.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Backend.Separator MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (G : Cslib.Complexity.Graph)

def mates (r x : ℕ) : List ℕ :=
  let m := (isolate G [r]).maximumMatching
  G.distinctVertices.filter fun y => decide ((x,y) ∈ m ∨ (y,x) ∈ m)

def mate (r x : ℕ) : ℕ := rowName (mates G r x)

variable (r x y : {i // i ∈ G.vertices})

theorem mem_mates : y.val ∈ mates G r x ↔ s(x,y) ∈ afterEdges G [r.val] := by
  rw [mates,List.mem_filter,Cslib.Complexity.Graph.mem_distinctVertices,
    and_iff_right y.property,decide_eq_true_eq]
  exact (Cslib.Complexity.Graph.maximumMatchingSubgraph_adj_iff (isolate G [r.val]) x y).symm.trans
    (mem_edges (M := (isolate G [r.val]).maximumMatchingSubgraph) (e := s(x,y))).symm

theorem mates_declared {i : ℕ} (h : i ∈ mates G r x) : i ∈ G.vertices :=
  Cslib.Complexity.Graph.mem_distinctVertices.mp (List.mem_filter.mp h).1

theorem matching_except_root (hc : IsFactorCritical G.induced) :
    IsEdgeMatching G.induced (afterEdges G [r.val]) ∧
      matchedFinset (afterEdges G [r.val]) = univ.erase r := by
  have ha : MaxOn G.induced (univ.erase r) (afterEdges G [r.val]) :=
    matchingAfter_maxOn G _ _ (by intro w; simp [Subtype.val_inj])
  obtain ⟨N,hn,hN⟩ := ((factorCritical_iff G.induced).mp hc).2 r
  have hle := ha.2.2 N hn hN.le
  refine ⟨ha.1,eq_of_subset_of_card_le ha.2.1 ?_⟩
  rw [← hN,matchedFinset_card_eq_two_mul hn,matchedFinset_card_eq_two_mul ha.1]
  omega

theorem mate_spec (hm : IsEdgeMatching G.induced (afterEdges G [r.val]))
    (hxy : s(x,y) ∈ afterEdges G [r.val]) : mate G r x = y.val := by
  have hmemb := (mem_mates G r x y).mpr hxy
  have hfirst : mate G r x ∈ mates G r x := by
    unfold mate
    cases hs : mates G r x with
    | nil => simp [hs] at hmemb
    | cons => exact List.mem_cons_self
  let z : {i // i ∈ G.vertices} := ⟨mate G r x,mates_declared G r x hfirst⟩
  exact congrArg Subtype.val (edgeMatching_eq_of_mk_mem hm ((mem_mates G r x z).mp hfirst) hxy)

attribute [local fun_prop] matchingAfter_polytime isolate_polytime Cslib.Complexity.Graph.computableInPolyTime_maximumMatching

@[fun_prop] theorem mates_polytime :
    ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ =>
      mates x.1.1 x.1.2 x.2) (encProd (encProd encGraph encNat) encNat) encNames := by
  unfold mates
  dsimp only
  apply ComputableInPolyTime.filterWithInput (encA := encNat) <;> fun_prop

@[fun_prop] theorem mate_polytime :
    ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × ℕ =>
      mate x.1.1 x.1.2 x.2) (encProd (encProd encGraph encNat) encNat) encNat :=
  rowName_polytime.comp mates_polytime

end MAP.Backend
