/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Structure
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Endpoint
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# The polynomial-time matching solver and the structural theory

This file is a separate Lake target. The input here is an encoded
auxiliary graph. The MAP label table is external to this computation.
-/

@[expose] public section
namespace MAP.Backend

open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity
open Turing.MultiTapeTM

/-- Executable cardinality query on a raw graph. -/
def size (G : Cslib.Complexity.Graph) : ℕ := G.maximumMatching.length

/-- The native algorithm computes the number appearing in Gallai–Edmonds. -/
theorem solver_size (G : Cslib.Complexity.Graph) : size G = maxMatchingSize G.induced :=
  (Cslib.Complexity.Graph.length_maximumMatching G).trans
    (MAP.Matching.maximum_size (Cslib.Complexity.Graph.maximumMatchingSubgraph_isMaximumMatching G))

/-- The optimum matching itself is usable by the structural theory. -/
theorem solver_edges (G : Cslib.Complexity.Graph) :
    IsMaxEdgeMatching G.induced (MAP.Matching.edges G.maximumMatchingSubgraph) :=
  MAP.Matching.maximum_edges (Cslib.Complexity.Graph.maximumMatchingSubgraph_isMaximumMatching G)

/-- This query has a polynomial-time certificate on fully encoded inputs.
The result is unary and bounded by the number of listed vertices. -/
theorem size_polytime : ComputableInPolyTime size encGraph encUnary :=
  (ComputableInPolyTime.length (encProd encNat encNat) (encL := Cslib.Complexity.Graph.encMatching)).comp
    Cslib.Complexity.Graph.computableInPolyTime_maximumMatching

/-- Apply the decomposition count to an actual computed answer. -/
theorem decomposition_count (G : Cslib.Complexity.Graph) :
    2 * size G + (inducedCompFinsets G.induced (gallaiD G.induced)).card =
      Fintype.card {v // v ∈ G.vertices} + (gallaiA G.induced).card := by
  rw [solver_size]
  exact (edmonds_gallai_decomposition G.induced).2.2.2

end MAP.Backend
