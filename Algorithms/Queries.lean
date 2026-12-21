/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Backend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Matching queries after vertex deletion

Keep the original vertex list and isolate the vertices to be deleted.
This preserves the type of the induced graph, including vertices that
were isolated before the query. A vertex occurring repeatedly in the
deletion list has the same effect as a single occurrence.
-/

@[expose] public section
namespace MAP.Backend

open Cslib.Complexity Turing.MultiTapeTM

/-- Suppress each edge touching a name in the list. -/
def isolate (G : Cslib.Complexity.Graph) (xs : List ℕ) : Cslib.Complexity.Graph :=
  ⟨G.vertices, G.edges.filter fun e => decide (e.1 ∉ xs ∧ e.2 ∉ xs)⟩

@[simp] theorem isolate_vertices (G : Cslib.Complexity.Graph) (xs : List ℕ) :
    (isolate G xs).vertices = G.vertices := rfl

theorem isolate_adj (G : Cslib.Complexity.Graph) (xs : List ℕ)
    (u v : {i // i ∈ G.vertices}) :
    (isolate G xs).induced.Adj u v ↔ G.induced.Adj u v ∧ u.val ∉ xs ∧ v.val ∉ xs := by
  change (isolate G xs).toSimpleGraph.Adj u.val v.val ↔
    G.toSimpleGraph.Adj u.val v.val ∧ u.val ∉ xs ∧ v.val ∉ xs
  simp only [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [isolate, List.mem_filter, decide_eq_true_eq]
  tauto

/-- Matching number after deletion, computed on the original encoded vertex set. -/
def sizeAfter (G : Cslib.Complexity.Graph) (xs : List ℕ) : ℕ :=
  size (isolate G xs)

theorem isolate_polytime :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => isolate p.1 p.2)
      (encProd encGraph (encList encNat)) encGraph := by
  unfold isolate
  fun_prop

theorem sizeAfter_polytime :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => sizeAfter p.1 p.2)
      (encProd encGraph (encList encNat)) encUnary :=
  size_polytime.comp isolate_polytime

/-- Return the witness matching itself in the original binary names. -/
theorem matchingAfter_polytime :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ =>
      (isolate p.1 p.2).maximumMatching)
      (encProd encGraph (encList encNat)) Cslib.Complexity.Graph.encMatching :=
  Cslib.Complexity.Graph.computableInPolyTime_maximumMatching.comp isolate_polytime

/-- Deletion criterion for a vertex missed by a maximum matching.
Reject undeclared names even if they do not occur in the edge list. -/
def exposableTest (G : Cslib.Complexity.Graph) (u : ℕ) : Bool :=
  decide (u ∈ G.vertices) && decide (sizeAfter G [u] = size G)

/-- Deletion criterion for an edge belonging to a maximum matching.
Require declared endpoints and actual adjacency in the input graph. -/
def allowedTest (G : Cslib.Complexity.Graph) (u v : ℕ) : Bool :=
  decide (u ∈ G.vertices ∧ v ∈ G.vertices) && G.adjBool u v &&
    decide (sizeAfter G [u,v] + 1 = size G)

theorem exposableTest_iff (G : Cslib.Complexity.Graph) (u : {i // i ∈ G.vertices}) :
    exposableTest G u = true ↔ sizeAfter G [u.val] = size G := by
  simp [exposableTest, u.property]

theorem allowedTest_iff (G : Cslib.Complexity.Graph) (u v : {i // i ∈ G.vertices}) :
    allowedTest G u v = true ↔ G.induced.Adj u v ∧ sizeAfter G [u.val,v.val] + 1 = size G := by
  simp [allowedTest, u.property, v.property]

attribute [local fun_prop] size_polytime sizeAfter_polytime

theorem exposableTest_polytime :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => exposableTest p.1 p.2)
      (encProd encGraph encNat) encBool := by
  unfold exposableTest
  fun_prop

theorem allowedTest_polytime :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ =>
      allowedTest p.1.1 p.1.2 p.2)
      (encProd (encProd encGraph encNat) encNat) encBool := by
  unfold allowedTest
  fun_prop

end MAP.Backend
