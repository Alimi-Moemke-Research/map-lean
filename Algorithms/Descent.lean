/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ContractionBackend
public import PieceBackend
import MAP.Lift
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Descending through the contraction sequence

A step stops when the selected region is the entire graph. Otherwise
contract it into its first declared name. In the history, keep every
strict descent and the terminal graph exactly once. The total cost
counts the new representatives listed in the plans for those graphs.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Backend.Separator MAP.Twins MAP.Contraction MAP.Mass
open Cslib.Combinatorics.HamiltonianAndGallai Cslib.Multigraph Cslib.WeightedCut
open Cslib.Complexity Turing.MultiTapeTM

/-- Pull a budget back along a graph isomorphism. Push the edge weights
forward and use the inverse image of each nontrivial cut. -/
theorem budget_of_iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {J : SimpleGraph V} {H : SimpleGraph W} [DecidableRel J.Adj] [DecidableRel H.Adj]
    (e : J ≃g H) {n : ℕ} (h : Budget H n) : Budget J n := by
  have hc := Fintype.card_congr e.toEquiv
  refine ⟨h.1.trans_eq hc.symm,fun w hw hcut => ?_⟩
  have hb := h.2 (aggregate e.mapEdgeSet w) (aggregate_nonneg _ hw) (by
    intro S hS
    have he : edgeCut ((fun a : H.edgeSet => a.val) ∘ e.mapEdgeSet) S =
        edgeCut (fun a : J.edgeSet => a.val) (lift e S) := by
      ext a
      exact (mem_cut_lift (fun b : J.edgeSet => b.val) e S).symm
    rw [sum_edgeCut_aggregate,he]
    exact hcut _ (nontrivial_lift e e.surjective hS))
  rwa [sum_aggregate,← hc] at hb

variable (G : Cslib.Complexity.Graph)

def repName : ℕ := rowName (localPlan G).1

def stopTest : Bool := decide ((localPlan G).1.length = G.distinctVertices.length)

def nextGraph : Cslib.Complexity.Graph :=
  if stopTest G then G else contract G (localPlan G).1 (repName G)

theorem nextGraph_bound : ContractionBound G (nextGraph G) := by
  unfold nextGraph
  split
  · exact ContractionBound.refl G
  · exact contractionBound_contract _ _ _

theorem nextGraph_fixed (h : stopTest G = true) : nextGraph G = G :=
  ite_eq_left h

theorem localPlan_sublist : (localPlan G).1.Sublist G.distinctVertices := by
  unfold localPlan
  split
  · exact .refl _
  · exact List.filter_sublist

theorem decode_scopeNames (xs : List ℕ) :
    decodeNames G (scopeNames G xs) = decodeNames G xs := by
  ext v
  simp [mem_scopeNames,v.property]

theorem localPlan_length : (localPlan G).1.length = (decodeNames G (localPlan G).1).card := by
  unfold localPlan
  split
  · have h : decodeNames G G.distinctVertices = univ :=
      eq_univ_of_forall (fun v => (mem_decodeNames G _).mpr
        (Graph.mem_distinctVertices.mpr v.property))
    dsimp only
    rw [h,card_univ,Graph.card_vertexSubtype,Graph.length_distinctVertices]
  · dsimp only [allowedRegion]
    rw [decode_scopeNames,scopeNames_length]

theorem stopTest_spec :
    stopTest G = true ↔ decodeNames G (localPlan G).1 = univ := by
  rw [stopTest,decide_eq_true_eq,localPlan_length,Graph.length_distinctVertices,
    ← Graph.card_vertexSubtype,card_eq_iff_eq_univ]

theorem stopTest_of_critical (conn : G.induced.Connected) (hc : IsFactorCritical G.induced) :
    stopTest G = true := by
  simp [stopTest,localPlan,(criticalTest_spec G conn).mpr hc]

theorem repName_mem (conn : G.induced.Connected) :
    repName G ∈ G.vertices ∧ repName G ∈ (localPlan G).1 := by
  obtain ⟨v,hv⟩ := (localPlan_spec G conn).1
  have hn := (mem_decodeNames G _).mp hv
  have hm : repName G ∈ (localPlan G).1 := by
    unfold repName
    cases h : (localPlan G).1 with
    | nil => simp [h] at hn
    | cons => exact List.mem_cons_self
  exact ⟨Graph.mem_distinctVertices.mp ((localPlan_sublist G).subset hm),hm⟩

def repVertex (conn : G.induced.Connected) : {v // v ∈ G.vertices} :=
  ⟨repName G,(repName_mem G conn).1⟩

/-- Identify the actual recursive input with the abstract quotient. -/
def nextGraphIso (conn : G.induced.Connected) (hs : stopTest G ≠ true) :
    contractGraph G.induced (decodeNames G (localPlan G).1) ≃g (nextGraph G).induced := by
  rw [nextGraph,ite_eq_right hs]
  exact contractIso G _ (repVertex G conn) (repName_mem G conn).2

theorem nextGraph_connected (conn : G.induced.Connected) : (nextGraph G).induced.Connected := by
  by_cases hs : stopTest G = true
  · rwa [nextGraph_fixed G hs]
  · exact (nextGraphIso G conn hs).connected_iff.mp
      (connected_collapse conn (localPlan_spec G conn).1)

/-- The next nonterminal step lowers the order by at least the local cost.
At least two distinct vertices remain after every strict step. -/
theorem nextGraph_order (conn : G.induced.Connected) (hs : stopTest G ≠ true) :
    2 ≤ (nextGraph G).distinctVertices.length ∧
      (nextGraph G).distinctVertices.length + (localPlan G).2.length ≤ G.distinctVertices.length ∧
      (nextGraph G).distinctVertices.length < G.distinctVertices.length := by
  have hn := mt (stopTest_spec G).mpr hs
  rw [Graph.length_distinctVertices,Graph.length_distinctVertices,
    ← Graph.card_vertexSubtype,← Graph.card_vertexSubtype,
    ← Fintype.card_congr (nextGraphIso G conn hs).toEquiv]
  exact ⟨two_le_card_quotient _ hn,(localPlan_spec G conn).2.2.1 hn⟩

theorem nextGraph_decrease (conn : G.induced.Connected) (hs : stopTest G ≠ true) :
    (nextGraph G).distinctVertices.length < G.distinctVertices.length :=
  (nextGraph_order G conn hs).2.2

/-- The selected region covers the graph at termination. A connected
one-vertex graph is factor-critical and needs no extra representatives. -/
theorem stop_budget (conn : G.induced.Connected) (hs : stopTest G = true) :
    Budget G.induced (localPlan G).2.length := by
  by_cases hn : 2 ≤ Fintype.card {v // v ∈ G.vertices}
  · exact (localPlan_spec G conn).2.2.2 hn ((stopTest_spec G).mp hs)
  have hc : IsFactorCritical G.induced := by
    by_contra h
    obtain ⟨P,_⟩ := localPlan_piece G conn h
    have := P.decrease
    have := Fintype.card_pos_iff.mpr (show Nonempty (MAP.Mass.Quotient P.X) from ⟨none⟩)
    omega
  have hp := Fintype.card_pos_iff.mpr conn.nonempty
  have he : Fintype.card {v // v ∈ G.vertices} = 1 := by omega
  simp only [localPlan,(criticalTest_spec G conn).mpr hc,ite_true,List.length_nil]
  refine ⟨by omega,fun w hw _ => ?_⟩
  rw [he,Nat.cast_one,sub_add_cancel,Nat.cast_zero]
  exact sum_nonneg fun e _ => hw e

/-- Lift the budget of the actual encoded recursive input. -/
theorem nextGraph_budget (conn : G.induced.Connected) (hs : stopTest G ≠ true) {n : ℕ}
    (h : Budget (nextGraph G).induced n) : Budget G.induced ((localPlan G).2.length + n) := by
  have hn := mt (stopTest_of_critical G conn) hs
  obtain ⟨P,b,_,hX,ht⟩ := localPlan_piece G conn hn
  have hb := budget_of_iso (nextGraphIso G conn hs) h
  rw [hX] at hb
  rw [ht,List.length_replicate]
  exact P.budget_lift hb

theorem nextGraph_iterate_connected (conn : G.induced.Connected) (k : ℕ) :
    (nextGraph^[k] G).induced.Connected := by
  induction k with
  | zero => exact conn
  | succ k ih => rw [Function.iterate_succ_apply']; exact nextGraph_connected _ ih

/-- At most n − 1 strict steps are possible on n distinct vertices. -/
theorem stop_after (conn : G.induced.Connected) (k : ℕ)
    (hk : G.distinctVertices.length ≤ k + 1) : stopTest (nextGraph^[k] G) = true := by
  induction k generalizing G with
  | zero =>
    by_contra hs
    have ho := nextGraph_order G conn hs
    omega
  | succ k ih =>
    by_cases hs : stopTest G = true
    · rwa [Function.iterate_fixed (nextGraph_fixed G hs)]
    · rw [Function.iterate_succ_apply]
      have hd := nextGraph_decrease G conn hs
      exact ih _ (nextGraph_connected G conn) (by omega)

theorem descent_stopped (conn : G.induced.Connected) :
    stopTest (nextGraph^[G.distinctVertices.length] G) = true :=
  stop_after G conn _ (Nat.le_succ _)

/-- Record every strict step before the time limit, then the current
graph. Repeated states after the stopping test are discarded. -/
def historyAt (k : ℕ) : List Cslib.Complexity.Graph :=
  ((contractionTrace nextGraph G k).filter fun H => !stopTest H) ++ [nextGraph^[k] G]

def descentHistory : List Cslib.Complexity.Graph := historyAt G G.distinctVertices.length

/-- Count every planned copy, including those on the terminal graph. -/
def descentCost : ℕ :=
  ((descentHistory G).flatMap fun H => (localPlan H).2).length

theorem historyAt_succ (k : ℕ) :
    historyAt G (k + 1) =
      if stopTest G then historyAt (nextGraph G) k else G :: historyAt (nextGraph G) k := by
  have ht : contractionTrace nextGraph G (k + 1) =
      G :: contractionTrace nextGraph (nextGraph G) k := by
    simp [contractionTrace,List.range_succ_eq_map,List.map_map,Function.comp_def,
      Function.iterate_succ_apply]
  rw [historyAt,ht,Function.iterate_succ_apply]
  by_cases hs : stopTest G = true <;> simp [hs,historyAt]

theorem historyAt_stable_of_stop (k : ℕ) (hs : stopTest (nextGraph^[k] G) = true) :
    historyAt G (k + 1) = historyAt G k := by
  unfold historyAt contractionTrace
  rw [List.range_succ,List.map_append,List.filter_append,Function.iterate_succ_apply',
    nextGraph_fixed _ hs]
  simp [hs]

theorem historyAt_stable (conn : G.induced.Connected) (k : ℕ)
    (hk : G.distinctVertices.length ≤ k + 1) : historyAt G (k + 1) = historyAt G k :=
  historyAt_stable_of_stop G k (stop_after G conn k hk)

theorem historyAt_eq (conn : G.induced.Connected) (k : ℕ) (hk : G.distinctVertices.length ≤ k) :
    historyAt G k = descentHistory G := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k h ih => exact (historyAt_stable G conn k (Nat.le_succ_of_le h)).trans ih

theorem descentHistory_stop (hs : stopTest G = true) : descentHistory G = [G] := by
  suffices ∀ k, historyAt G k = [G] from this _
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rwa [historyAt_succ,ite_eq_left hs,nextGraph_fixed G hs]

theorem descentHistory_step (conn : G.induced.Connected) (hs : stopTest G ≠ true) :
    descentHistory G = G :: descentHistory (nextGraph G) := by
  rw [← historyAt_eq G conn (G.distinctVertices.length + 1) (Nat.le_succ _),
    historyAt_succ,ite_eq_right hs,
    historyAt_eq _ (nextGraph_connected G conn) _ (nextGraph_decrease G conn hs).le]

theorem descentCost_stop (hs : stopTest G = true) : descentCost G = (localPlan G).2.length := by
  simp [descentCost,descentHistory_stop G hs]

theorem descentCost_step (conn : G.induced.Connected) (hs : stopTest G ≠ true) :
    descentCost G = (localPlan G).2.length + descentCost (nextGraph G) := by
  rw [descentCost,descentHistory_step G conn hs,List.flatMap_cons,List.length_append]
  rfl

theorem descent_budget (G : Cslib.Complexity.Graph) (conn : G.induced.Connected) :
    Budget G.induced (descentCost G) := by
  by_cases hs : stopTest G = true
  · rw [descentCost_stop G hs]
    exact stop_budget G conn hs
  · rw [descentCost_step G conn hs]
    exact nextGraph_budget G conn hs (descent_budget _ (nextGraph_connected G conn))
termination_by G.distinctVertices.length
decreasing_by exact nextGraph_decrease G conn hs

theorem descentCost_le (conn : G.induced.Connected) :
    descentCost G + 1 ≤ G.distinctVertices.length := by
  rw [Graph.length_distinctVertices,← Graph.card_vertexSubtype]
  exact (descent_budget G conn).1

theorem descentHistory_length (G : Cslib.Complexity.Graph) (conn : G.induced.Connected) :
    (descentHistory G).length ≤ G.distinctVertices.length := by
  by_cases hs : stopTest G = true
  · rw [descentHistory_stop G hs]
    exact Nat.le_trans (show 1 ≤ descentCost G + 1 from Nat.succ_pos _) (descentCost_le G conn)
  · rw [descentHistory_step G conn hs,List.length_cons]
    exact Nat.succ_le_of_lt ((descentHistory_length _ (nextGraph_connected G conn)).trans_lt
      (nextGraph_decrease G conn hs))
termination_by G.distinctVertices.length
decreasing_by exact nextGraph_decrease G conn hs

/-- The history consists of the consecutive graphs up to and including
the first successful stopping test. The index k counts strict steps. -/
theorem descentHistory_spec (conn : G.induced.Connected) :
    ∃ k < G.distinctVertices.length, descentHistory G = contractionTrace nextGraph G (k + 1) ∧
      stopTest (nextGraph^[k] G) = true ∧ ∀ j < k, stopTest (nextGraph^[j] G) ≠ true := by
  have hex : ∃ k, stopTest (nextGraph^[k] G) = true := ⟨_,descent_stopped G conn⟩
  let k := Nat.find hex
  have hs : stopTest (nextGraph^[k] G) = true := Nat.find_spec hex
  have hprev : ∀ j < k, stopTest (nextGraph^[j] G) ≠ true := fun _ h => Nat.find_min hex h
  have hp := descentCost_le G conn
  have hk : k ≤ G.distinctVertices.length - 1 :=
    Nat.find_min' hex (stop_after G conn _ (by omega))
  refine ⟨k,by omega,?_,hs,hprev⟩
  have hstable (m : ℕ) (hm : k ≤ m) : historyAt G m = historyAt G k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction j with
    | zero => rfl
    | succ j ih =>
      have ht : stopTest (nextGraph^[k + j] G) = true := by
        rwa [Nat.add_comm,Function.iterate_add_apply,Function.iterate_fixed (nextGraph_fixed _ hs)]
      exact (historyAt_stable_of_stop G _ ht).trans ih
  have hf : ((contractionTrace nextGraph G k).filter fun H => !stopTest H) =
      contractionTrace nextGraph G k := by
    apply List.filter_eq_self.mpr
    intro H hH
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hH
    simp [hprev j (List.mem_range.mp hj)]
  rw [descentHistory,hstable _ (by omega),historyAt,hf]
  simp [contractionTrace,List.range_succ]

theorem descentCost_sum :
    descentCost G = ((descentHistory G).map fun H => (localPlan H).2.length).sum := by
  simp [descentCost,List.length_flatMap]

/-- Pull an expansion of the whole graph back along a graph isomorphism,
retaining its representative set and the projection multiplicities. -/
theorem expandable_of_iso {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {J : SimpleGraph V} {H : SimpleGraph W} [DecidableRel J.Adj] [DecidableRel H.Adj]
    (e : J ≃g H) {n : ℕ} (h : Expandable H univ n) : Expandable J univ n := by
  obtain ⟨U,fin,dec,K,d,π,fc,hπ,hK,hcard⟩ := h
  refine ⟨U,fin,dec,K,d,e.symm ∘ π,fc,?_,?_,?_⟩
  · apply eq_univ_of_forall
    intro v
    obtain ⟨u,hu,he⟩ := mem_image.mp (show e v ∈ univ.image π by rw [hπ]; exact mem_univ _)
    exact mem_image.mpr ⟨u,hu,by simp [he]⟩
  · intro a b
    rw [hK]
    exact and_congr Iff.rfl (or_congr e.symm.injective.eq_iff.symm e.symm.map_rel_iff.symm)
  · rwa [card_univ,Fintype.card_congr e.toEquiv,← card_univ]

/-- The computed cost suffices for a factor-critical expansion by Lemma 5.1. -/
theorem descent_expandable (G : Cslib.Complexity.Graph) (conn : G.induced.Connected) :
    Expandable G.induced univ (descentCost G) := by
  have hp := localPlan_spec G conn
  by_cases hs : stopTest G = true
  · rw [descentCost_stop G hs]
    have he := hp.2.1
    rwa [(stopTest_spec G).mp hs] at he
  · rw [descentCost_step G conn hs]
    exact liftExpansion hp.1 (mt (stopTest_spec G).mpr hs) hp.2.1
      (expandable_of_iso (nextGraphIso G conn hs) (descent_expandable _ (nextGraph_connected G conn)))
termination_by G.distinctVertices.length
decreasing_by exact nextGraph_decrease G conn hs

section Time

@[fun_prop] theorem repName_polytime : ComputableInPolyTime repName encGraph encNat :=
  rowName_polytime.comp localPlan_polytime.fst'

@[fun_prop] theorem stopTest_polytime : ComputableInPolyTime stopTest encGraph encBool := by
  unfold stopTest
  fun_prop

@[fun_prop] theorem nextGraph_polytime : ComputableInPolyTime nextGraph encGraph encGraph := by
  have hc := contract_polytime.comp
    (g := fun H : Cslib.Complexity.Graph => ((H,(localPlan H).1),repName H))
    ((ComputableInPolyTime.id'.prod localPlan_polytime.fst').prod repName_polytime)
  exact stopTest_polytime.ite ComputableInPolyTime.id' hc

theorem descentGraph_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => nextGraph^[x.2] x.1)
      (encProd encGraph encUnary) encGraph :=
  iterate_contractions_polytime (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
    nextGraph_polytime nextGraph_bound

@[fun_prop] theorem historyAt_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => historyAt x.1 x.2)
      (encProd encGraph encUnary) (encList encGraph) := by
  have ht := contractionTrace_polytime nextGraph_polytime nextGraph_bound
  have hf : ComputableInPolyTime (fun l : List Cslib.Complexity.Graph =>
      l.filter fun H => !stopTest H) (encList encGraph) (encList encGraph) := by fun_prop
  have hl : ComputableInPolyTime (fun H : Cslib.Complexity.Graph => [H])
      encGraph (encList encGraph) := by fun_prop
  exact (ComputableInPolyTime.listAppend encGraph).comp
    ((hf.comp ht).prod (hl.comp descentGraph_polytime))

@[fun_prop] theorem descentHistory_polytime :
    ComputableInPolyTime descentHistory encGraph (encList encGraph) := by
  exact historyAt_polytime.comp (g := fun H => (H,H.distinctVertices.length)) (by fun_prop)

@[fun_prop] theorem descentCost_polytime :
    ComputableInPolyTime descentCost encGraph encUnary := by
  unfold descentCost
  fun_prop

end Time

end MAP.Backend
