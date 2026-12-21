/- SPDX-License-Identifier: Apache-2.0 -/
module

public import PieceBackend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup

/-!
# A graph of true twins from a list of projections

A representative is identified by its position, starting at zero. The
name stored at that position is its projection in the original graph.
Only the number of positions is enumerated. The binary vertex identifiers
in the input may be arbitrarily large.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Backend.Separator MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (G : Cslib.Complexity.Graph) (xs : List ℕ)

/-- Default value used only for queries at invalid positions. -/
def nameAt (i : ℕ) : ℕ := xs[i]?.getD 0

def twinGraph : Cslib.Complexity.Graph :=
  let ids := List.range xs.length
  ⟨ids, (ids.flatMap fun i => ids.map fun j => (i,j)).filter fun e =>
    decide (nameAt xs e.1 = nameAt xs e.2) || G.adjBool (nameAt xs e.1) (nameAt xs e.2)⟩

@[simp] theorem twinGraph_vertex {i : ℕ} : i ∈ (twinGraph G xs).vertices ↔ i < xs.length :=
  List.mem_range

theorem twinGraph_adj (i j : {k // k ∈ (twinGraph G xs).vertices}) :
    (twinGraph G xs).induced.Adj i j ↔ i ≠ j ∧
      (nameAt xs i.val = nameAt xs j.val ∨ G.toSimpleGraph.Adj (nameAt xs i.val) (nameAt xs j.val)) := by
  have hi := (twinGraph_vertex G xs).mp i.property
  have hj := (twinGraph_vertex G xs).mp j.property
  have hs : G.toSimpleGraph.Adj (nameAt xs i.val) (nameAt xs j.val) ↔
      G.toSimpleGraph.Adj (nameAt xs j.val) (nameAt xs i.val) := SimpleGraph.adj_comm _ _ _
  rw [Cslib.Complexity.Graph.induced_adj, Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [twinGraph,List.mem_filter,List.mem_flatMap,List.mem_range,List.mem_map,
    Prod.mk.injEq,exists_eq_right_right,hi,hj,true_and,Bool.or_eq_true,decide_eq_true_eq,
    Cslib.Complexity.Graph.adjBool_eq_true_iff,← hs,ne_eq,Subtype.val_inj]
  grind

@[fun_prop] theorem nameAt_polytime :
    ComputableInPolyTime (fun x : List ℕ × ℕ => nameAt x.1 x.2)
      (encProd encNames encNat) encNat := by
  unfold nameAt
  fun_prop

attribute [local fun_prop] ComputableInPolyTime.range_binary'

@[fun_prop] theorem pairList_polytime :
    ComputableInPolyTime (fun xs : List ℕ =>
      xs.flatMap fun i => xs.map fun j => (i,j)) encNames encEdgeList := by
  fun_prop

@[fun_prop] theorem twinGraph_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × List ℕ => twinGraph x.1 x.2)
      (encProd encGraph encNames) encGraph := by
  unfold twinGraph
  fun_prop
