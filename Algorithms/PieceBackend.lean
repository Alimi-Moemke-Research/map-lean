/- SPDX-License-Identifier: Apache-2.0 -/
module

public import AllowedBackend
public import MAP.Recursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Choosing the region and its true twins in polynomial time

The first list gives the original names of a region. The second lists the
projection of each new representative, with repetitions. Both lists use
only declared vertex names. A factor-critical graph terminates the search
with the whole region and an empty second list.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Backend.Separator MAP.Matching MAP.Twins
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (G : Cslib.Complexity.Graph)

def forcedNames : List ℕ :=
  G.distinctVertices.filter fun u => decide (u ∉ dNames G)

theorem mem_forcedNames (v : {i // i ∈ G.vertices}) :
    v.val ∈ forcedNames G ↔ v ∉ gallaiD G.induced := by
  simp [forcedNames,Cslib.Complexity.Graph.mem_distinctVertices,v.property,mem_dNames]

theorem forcedNames_empty (conn : G.induced.Connected) :
    forcedNames G = [] ↔ IsFactorCritical G.induced := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨v,hv⟩ := Gallai.exists_nonexposable G.induced conn hn
    have := (mem_forcedNames G v).mpr hv
    simp [h] at this
  · intro hc
    by_contra hn
    obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ hn
    have hvG := Cslib.Complexity.Graph.mem_distinctVertices.mp (List.mem_filter.mp hv).1
    let i : {j // j ∈ G.vertices} := ⟨v,hvG⟩
    obtain ⟨M,hm,hcov⟩ := ((factorCritical_iff G.induced).mp hc).2 i
    have hcard := card_erase_add_one (mem_univ i)
    rw [← hcov,matchedFinset_card_eq_two_mul hm,card_univ] at hcard
    apply (mem_forcedNames G i).mp hv
    exact (mem_gallaiD_iff G.induced i).mpr
      ⟨M,near_perfect_edge_max hm hcard,by rw [hcov]; exact notMem_erase _ _⟩

/-- On connected inputs this test detects exactly when no copies are needed. -/
def criticalTest : Bool := decide ((forcedNames G).length = 0)

theorem criticalTest_spec (conn : G.induced.Connected) :
    criticalTest G = true ↔ IsFactorCritical G.induced := by
  simp only [criticalTest,decide_eq_true_eq,List.length_eq_zero_iff,forcedNames_empty G conn]

def localCost (i : ℕ) := (allowedRows G i).length - (barrierF G i).length + 1

def localPlan : List ℕ × List ℕ :=
  if criticalTest G then (G.distinctVertices,[])
  else
    let i := rowName (forcedNames G)
    (allowedRegion G i, List.replicate (localCost G i) (rowName (barrierF G i)))

@[fun_prop] theorem forcedNames_polytime :
    ComputableInPolyTime forcedNames encGraph encNames := by
  unfold forcedNames
  fun_prop

@[fun_prop] theorem criticalTest_polytime :
    ComputableInPolyTime criticalTest encGraph encBool := by
  unfold criticalTest
  fun_prop

@[fun_prop] theorem localCost_polytime :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × ℕ => localCost p.1 p.2)
      (encProd encGraph encNat) encUnary := by
  unfold localCost
  fun_prop

@[fun_prop] theorem localPlan_polytime :
    ComputableInPolyTime localPlan encGraph (encProd encNames encNames) := by
  unfold localPlan
  fun_prop

private theorem rowName_member {xs : List ℕ} (h : xs ≠ []) : rowName xs ∈ xs := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons => exact List.mem_cons_self

/-- The selected region and the explicit sequence of copies agree with
one concrete instance of the expansion recurrence. -/
theorem localPlan_piece (conn : G.induced.Connected) (hn : ¬ IsFactorCritical G.induced) :
    ∃ (P : Piece G.induced) (b : {j // j ∈ G.vertices}), b ∈ P.F ∧
      decodeNames G (localPlan G).1 = P.X ∧
      (localPlan G).2 = List.replicate P.cost b.val := by
  have huv := rowName_member (mt (forcedNames_empty G conn).mp hn)
  have hu := Cslib.Complexity.Graph.mem_distinctVertices.mp (List.mem_filter.mp huv).1
  let i : {j // j ∈ G.vertices} := ⟨rowName (forcedNames G),hu⟩
  have hi := (mem_forcedNames G i).mp huv
  obtain ⟨hb,hN,hFA,hmin,_⟩ := allowedDecomposition_spec G i conn hi
  let P : Piece G.induced :=
    ⟨decodeRows G (barrierRows G i),decodeNames G (barrierF G i),hmin,hb.pairwise,
      fun L hL => (disjoint_biUnion_right ..).mp (hb.ad.mono_left hFA) L hL,hN,hb.critical⟩
  have hmem := rowName_member (List.ne_nil_of_length_pos (allowedRows_length G i conn hi).1)
  have hv := (mem_scopeNames _ _).mp ((solveRows_sublist G _ _).subset hmem)
  let b : {j // j ∈ G.vertices} := ⟨rowName (barrierF G i),hv.1⟩
  have fail : criticalTest G ≠ true := mt (criticalTest_spec G conn).mp hn
  rw [localPlan,ite_eq_right fail]
  refine ⟨P,b,(mem_decodeNames G _).mpr hmem,?_,?_⟩
  · change decodeNames G (allowedRegion G i) = P.X
    rw [allowedRegion_spec,allowedRows_spec G i hi]
    rfl
  · change List.replicate (localCost G i) b.val = List.replicate P.cost b.val
    have hc : localCost G i = P.cost := by
      rw [localCost,allowedRows,confinedRows_length G _ _ (barrierRows_unique G i)
        (fun _ hK => (barrier_spec G i hi).neighbors_subset hK) _ (barrierRows_nodup G i),
        barrierF,solveRows_length]
      rfl
    rw [hc]

/-- The locally computed number of copies pays for the region and
strictly decreases the graph order after contraction. -/
theorem localPlan_spec (conn : G.induced.Connected) :
    let X := decodeNames G (localPlan G).1
    let t := (localPlan G).2.length
    X.Nonempty ∧ Expandable G.induced X t ∧
      (X ≠ univ → Fintype.card (Mass.Quotient X) + t ≤ Fintype.card {i // i ∈ G.vertices} ∧
        Fintype.card (Mass.Quotient X) < Fintype.card {i // i ∈ G.vertices}) ∧
      (2 ≤ Fintype.card {i // i ∈ G.vertices} → X = univ → Budget G.induced t) := by
  by_cases hc : IsFactorCritical G.induced
  · have h : decodeNames G G.distinctVertices = univ := by
      exact eq_univ_of_forall (fun u => (mem_decodeNames G _).mpr
        (Cslib.Complexity.Graph.mem_distinctVertices.mpr u.property))
    simp only [localPlan,(criticalTest_spec G conn).mpr hc,ite_true,h,List.length_nil]
    obtain ⟨v⟩ := conn.nonempty
    exact ⟨⟨v,mem_univ _⟩,expandable_zero hc,fun h => (h rfl).elim,
      fun hn _ => budget_zero G.induced hn⟩
  · obtain ⟨P,_,_,hx,hc'⟩ := localPlan_piece G conn hc
    simp only [hx,hc',List.length_replicate]
    exact ⟨P.nonempty,P.expansion,fun _ => ⟨P.order,P.decrease⟩,fun _ => P.budget_full⟩

/-- The local expansion is factor-critical for the particular copied
vertex named by the algorithm. -/
theorem localPlan_critical (conn : G.induced.Connected) (hn : ¬ IsFactorCritical G.induced) :
    ∃ (b : {j // j ∈ G.vertices}) (t : ℕ), b ∈ decodeNames G (localPlan G).1 ∧
      (localPlan G).2 = List.replicate t b.val ∧
      IsFactorCritical ((Twins.graph G.induced b t).induce
        (↑(expanded (decodeNames G (localPlan G).1) t) :
          Set ({j // j ∈ G.vertices} ⊕ Fin t))) := by
  obtain ⟨P,b,hb,hx,ht⟩ := localPlan_piece G conn hn
  rw [hx,ht]
  have hfc : ∀ L ∈ P.H, IsFactorCritical (G.induced.induce (L : Set _)) := by
    intro L hL
    exact (factorCritical_induce_iff G.induced L).mpr
      ⟨P.H_nonempty L hL,P.critical L (P.H_subset hL)⟩
  have hc : P.cost = P.H.card + 1 - P.F.card := by
    have hh : P.F.card ≤ P.H.card := P.minimal.large
    unfold Piece.cost
    omega
  exact ⟨b,P.cost,mem_union_left _ hb,rfl,local_factorCritical P.minimal
    (H := P.H) rfl P.H_pairwise ((disjoint_biUnion_right ..).mpr P.H_disjoint)
    hfc (fun L hL => P.neighbors L (P.H_subset hL)) hb hc⟩

end MAP.Backend
