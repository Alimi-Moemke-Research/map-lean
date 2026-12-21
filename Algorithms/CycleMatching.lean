/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Input
public import QueriesSpec
public import MAP.Blocks
public import MAP.ToughGraph
public import MAP.OddEar
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# A perfect matching through a prescribed paid edge

Isolate the endpoints of the prescribed edge, run the matching solver,
and put the prescribed edge back. The allowed-edge test guarantees
maximum cardinality. A perfect matching then guarantees coverage.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

abbrev encCycleInput := encProd encInput encRow

variable (I : Input)

/-- The full graph contains all free and paid adjacencies. -/
abbrev fullInput : Cslib.Complexity.Graph :=
  ⟨I.1,I.2.1.map Prod.snd ++ I.2.2.map Prod.snd⟩

def cyclePairs (r : Row) : List (ℕ × ℕ) :=
  r.2 :: (isolate (fullInput I) [r.2.1,r.2.2]).maximumMatching

@[fun_prop] theorem fullInput_polytime :
    ComputableInPolyTime fullInput encInput encGraph := by
  unfold fullInput
  fun_prop

attribute [local fun_prop] isolate_polytime Cslib.Complexity.Graph.computableInPolyTime_maximumMatching

@[fun_prop] theorem cyclePairs_polytime :
    ComputableInPolyTime (fun x : Input × Row => cyclePairs x.1 x.2)
      encCycleInput Cslib.Complexity.Graph.encMatching := by
  unfold cyclePairs
  fun_prop

theorem raw_rows_adj {vs : List ℕ} {t : Table} (h : ValidTable vs t)
    (u v : {i // i ∈ vs}) :
    ((u.val,v.val) ∈ t.map Prod.snd ∨ (v.val,u.val) ∈ t.map Prod.snd) ↔
      ∃ e : Entry t, endpoints h e = s(u,v) := by
  simp only [List.mem_map,Prod.ext_iff,endpoints,Sym2.eq_iff,Subtype.ext_iff]
  constructor
  · rintro (⟨e,he,hu,hv⟩ | ⟨e,he,hv,hu⟩)
    · exact ⟨⟨e,he⟩,.inl ⟨hu,hv⟩⟩
    · exact ⟨⟨e,he⟩,.inr ⟨hv,hu⟩⟩
  · rintro ⟨e,⟨hu,hv⟩ | ⟨hv,hu⟩⟩
    · exact .inl ⟨e.val,e.property,hu,hv⟩
    · exact .inr ⟨e.val,e.property,hv,hu⟩

variable (h : Valid I)

theorem fullInput_induced : (fullInput I).induced = (network I h).fullGraph := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  change (fullInput I).toSimpleGraph.Adj u.val v.val ↔ _
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [fullInput,List.mem_append]
  rw [or_or_or_comm,raw_rows_adj h.1,raw_rows_adj h.2]
  change u.val ≠ v.val ∧ ((∃ f, (network I h).free f = s(u,v)) ∨
    ∃ e, (network I h).paid e = s(u,v)) ↔ _
  rw [← (network I h).fullGraph_adj_iff]
  exact and_iff_right_of_imp fun ha he => ha.ne (Subtype.ext he)

private theorem max_switch {V : Type} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [d : DecidableRel G.Adj] [d' : DecidableRel H.Adj]
    (he : G = H) (M : Finset (Sym2 V)) :
    IsMaxEdgeMatching G M ↔ IsMaxEdgeMatching H M := by
  subst H
  rw [Subsingleton.elim d' d]

theorem fullInput_allowed (u v : Vtx I) :
    allowedTest (fullInput I) u.val v.val = true ↔ Allowed (network I h).fullGraph u v := by
  rw [allowedTest_spec (fullInput I) u v]
  exact exists_congr fun M => and_congr_left' (max_switch (fullInput_induced I h) M)

variable (e : Entry I.2.2)

def paidLeft : Vtx I := ⟨e.val.2.1,(h.2.2 _ e.property).1⟩
def paidRight : Vtx I := ⟨e.val.2.2,(h.2.2 _ e.property).2.1⟩

theorem paid_ends : (network I h).paid e = s(paidLeft I h e,paidRight I h e) := rfl

noncomputable def cycleMatch : Finset (Sym2 (Vtx I)) :=
  insert ((network I h).paid e) (afterEdges (fullInput I) [e.val.2.1,e.val.2.2])

theorem paid_mem_cycleMatch : (network I h).paid e ∈ cycleMatch I h e :=
  mem_insert_self ..

theorem mem_cycleMatch (u v : Vtx I) :
    s(u,v) ∈ cycleMatch I h e ↔
      (u.val,v.val) ∈ cyclePairs I e.val ∨ (v.val,u.val) ∈ cyclePairs I e.val := by
  let H := isolate (fullInput I) [e.val.2.1,e.val.2.2]
  have ha : s(u,v) ∈ afterEdges (fullInput I) [e.val.2.1,e.val.2.2] ↔
      (u.val,v.val) ∈ H.maximumMatching ∨ (v.val,u.val) ∈ H.maximumMatching :=
    (mem_edges (M := H.maximumMatchingSubgraph) (e := s(u,v))).trans
      (Cslib.Complexity.Graph.maximumMatchingSubgraph_adj_iff H u v)
  rw [cycleMatch,mem_insert,ha,paid_ends,Sym2.eq_iff]
  simp only [cyclePairs,H,List.mem_cons,Prod.ext_iff,Subtype.ext_iff,paidLeft,paidRight]
  rw [and_comm (a := u.val = e.val.2.2) (b := v.val = e.val.2.1),or_or_or_comm]

theorem cycleMatch_perfect
    (ha : allowedTest (fullInput I) e.val.2.1 e.val.2.2 = true)
    (hp : Matchable (network I h).fullGraph univ) :
    IsEdgeMatching (network I h).fullGraph (cycleMatch I h e) ∧
      matchedFinset (cycleMatch I h e) = univ := by
  have hm := (max_switch (fullInput_induced I h) (cycleMatch I h e)).mp
    (allowedTest_witness (fullInput I) (paidLeft I h e) (paidRight I h e) ha)
  obtain ⟨M,hM,hcov⟩ := hp
  refine ⟨hm.1,eq_of_subset_of_card_le (subset_univ _) ?_⟩
  rw [← hcov,matchedFinset_card_eq_two_mul hM,matchedFinset_card_eq_two_mul hm.1,hm.2]
  exact Nat.mul_le_mul_left _ (matching_card_le_max _ hM)

end MAP.Backend
