/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Queries
public import MAP.Deletion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Correctness of the encoded deletion tests

The declarations below use the original vertex subtype even when the solver
is called on the graph after a deletion. Query results can therefore be used
directly as matching witnesses in the structural theory.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

private theorem matching_congr {V : Type} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [d : DecidableRel G.Adj] [e : DecidableRel H.Adj]
    {M : Finset (Sym2 V)} (h : G = H) (hM : IsMaxEdgeMatching G M) :
    IsMaxEdgeMatching H M := by
  subst H
  rwa [Subsingleton.elim e d]

variable (G : Cslib.Complexity.Graph) (xs : List ℕ)
    (S : Finset {i // i ∈ G.vertices})
    (hS : ∀ i : {i // i ∈ G.vertices}, i ∈ S ↔ i.val ∉ xs)

include hS in
theorem isolate_eq_keep :
    (isolate G xs).induced = keep G.induced S := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  change (isolate G xs).induced.Adj u v ↔ G.induced.Adj u v ∧ u ∈ S ∧ v ∈ S
  exact (isolate_adj G xs u v).trans (and_congr Iff.rfl (and_congr (hS u).symm (hS v).symm))

include hS in
/-- The matching returned after deleting a list of names is maximum on the
graph restricted to the remaining vertices. -/
theorem matchingAfter_keep :
    IsMaxEdgeMatching (keep G.induced S)
      (edges (isolate G xs).maximumMatchingSubgraph) :=
  matching_congr (V := {i // i ∈ G.vertices})
    (G := (isolate G xs).induced) (H := keep G.induced S)
    (M := edges (isolate G xs).maximumMatchingSubgraph)
    (d := Cslib.Complexity.Graph.instDecidableRelInducedAdj (isolate G xs))
    (e := inferInstanceAs (DecidableRel (keep G.induced S).Adj))
    (isolate_eq_keep G xs S hS) (solver_edges (isolate G xs))

include hS in
theorem matchingAfter_maxOn :
    MaxOn G.induced S (edges (isolate G xs).maximumMatchingSubgraph) :=
  max_keep_iff.mp (matchingAfter_keep G xs S hS)

include hS in
theorem sizeAfter_eq_keep :
    sizeAfter G xs = maxMatchingSize (keep G.induced S) :=
  (Cslib.Complexity.Graph.length_maximumMatching (isolate G xs)).trans
    ((card_edges _).symm.trans (matchingAfter_keep G xs S hS).2)

theorem exposableTest_spec (u : {i // i ∈ G.vertices}) :
    exposableTest G u = true ↔ u ∈ gallaiD G.induced := by
  rw [exposableTest_iff, mem_gallaiD_iff_keep, solver_size,
    sizeAfter_eq_keep G [u.val] (univ.erase u)]
  intro v
  simp [Subtype.val_inj]

theorem allowedTest_spec (u v : {i // i ∈ G.vertices}) :
    allowedTest G u v = true ↔ Allowed G.induced u v := by
  rw [allowedTest_iff, solver_size,
    sizeAfter_eq_keep G [u.val,v.val] (univ \ {u,v})]
  · constructor
    · exact fun ⟨h,hs⟩ => (allowed_iff_keep h).mpr hs
    · intro h
      have ha : G.induced.Adj u v := by
        obtain ⟨M,hM,he⟩ := h
        exact G.induced.mem_edgeFinset.mp (hM.1.1 he)
      exact ⟨ha,(allowed_iff_keep ha).mp h⟩
  · intro w
    simp [Subtype.val_inj]

/-- Edge-set reading of the executable matching after deletion. -/
noncomputable def afterEdges : Finset (Sym2 {i // i ∈ G.vertices}) :=
  edges (isolate G xs).maximumMatchingSubgraph

theorem afterEdges_card : (afterEdges G xs).card = sizeAfter G xs :=
  (card_edges _).trans (Cslib.Complexity.Graph.length_maximumMatching (isolate G xs)).symm

/-- Deleting an exposable vertex produces a concrete maximum matching missing it. -/
theorem exposableTest_witness (u : {i // i ∈ G.vertices}) (h : exposableTest G u = true) :
    IsMaxEdgeMatching G.induced (afterEdges G [u.val]) ∧
      u ∉ matchedFinset (afterEdges G [u.val]) := by
  have hm : MaxOn G.induced (univ.erase u) (afterEdges G [u.val]) :=
    matchingAfter_maxOn G _ _ (by intro w; simp [Subtype.val_inj])
  exact ⟨⟨hm.1, (afterEdges_card G _).trans
    (((exposableTest_iff G u).mp h).trans (solver_size G))⟩,
    fun hu => notMem_erase _ _ (hm.2.1 hu)⟩

/-- An accepted edge plus the matching after deleting its endpoints is maximum. -/
theorem allowedTest_witness (u v : {i // i ∈ G.vertices}) (h : allowedTest G u v = true) :
    IsMaxEdgeMatching G.induced (insert s(u,v) (afterEdges G [u.val,v.val])) := by
  obtain ⟨hadj,hs⟩ := (allowedTest_iff G u v).mp h
  have hm : MaxOn G.induced (univ \ {u,v}) (afterEdges G [u.val,v.val]) :=
    matchingAfter_maxOn G _ _ (by intro w; simp [Subtype.val_inj])
  obtain ⟨hm',hc⟩ := add_prescribed hadj hm.1
    (fun hu => (mem_sdiff.mp (hm.2.1 hu)).2 (by simp))
    (fun hv => (mem_sdiff.mp (hm.2.1 hv)).2 (by simp))
  exact ⟨hm', by rw [hc, afterEdges_card, hs, solver_size]⟩

/-! ## Computing the three Gallai–Edmonds classes -/

/-- Distinct names of vertices missed by some maximum matching. -/
def dNames : List ℕ := G.distinctVertices.filter (exposableTest G)

/-- The external neighborhood of the exposable vertices. -/
def aNames : List ℕ :=
  let ds := dNames G
  G.distinctVertices.filter fun a => decide (a ∉ ds) && ds.any (G.adjBool a)

/-- The residual class. -/
def cNames : List ℕ :=
  let ds := dNames G
  let as := aNames G
  G.distinctVertices.filter fun c => decide (c ∉ ds ∧ c ∉ as)

theorem names_nodup : (dNames G).Nodup ∧ (aNames G).Nodup ∧ (cNames G).Nodup :=
  ⟨G.nodup_distinctVertices.filter _, G.nodup_distinctVertices.filter _,
    G.nodup_distinctVertices.filter _⟩

theorem mem_dNames (u : {i // i ∈ G.vertices}) : u.val ∈ dNames G ↔ u ∈ gallaiD G.induced := by
  rw [dNames, List.mem_filter, Cslib.Complexity.Graph.mem_distinctVertices, exposableTest_spec]
  exact and_iff_right u.property

theorem mem_aNames (u : {i // i ∈ G.vertices}) : u.val ∈ aNames G ↔ u ∈ gallaiA G.induced := by
  simp only [aNames, List.mem_filter, Cslib.Complexity.Graph.mem_distinctVertices, u.property,
    true_and, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    Cslib.Complexity.Graph.adjBool_eq_true_iff, mem_dNames G u, gallaiA, mem_filter,
    mem_sdiff, mem_univ, Cslib.Complexity.Graph.induced_adj]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨w,hw,hadj⟩
    have hv := Cslib.Complexity.Graph.mem_distinctVertices.mp (List.mem_filter.mp hw).1
    exact ⟨⟨w,hv⟩, (mem_dNames G ⟨w,hv⟩).mp hw, hadj⟩
  · rintro ⟨w,hw,hadj⟩
    exact ⟨w.val, (mem_dNames G w).mpr hw, hadj⟩

theorem mem_cNames (u : {i // i ∈ G.vertices}) : u.val ∈ cNames G ↔ u ∈ gallaiC G.induced := by
  simp [cNames, Cslib.Complexity.Graph.mem_distinctVertices, u.property, gallaiC,
    mem_dNames G u, mem_aNames G u]

@[fun_prop] theorem dNames_polytime :
    ComputableInPolyTime dNames encGraph (encList encNat) :=
  ComputableInPolyTime.filterWithInput
    Cslib.Complexity.Graph.computableInPolyTime_distinctVertices exposableTest_polytime

@[fun_prop] theorem aNames_polytime :
    ComputableInPolyTime aNames encGraph (encList encNat) := by
  unfold aNames
  fun_prop

@[fun_prop] theorem cNames_polytime :
    ComputableInPolyTime cNames encGraph (encList encNat) := by
  unfold cNames
  fun_prop

end MAP.Backend
