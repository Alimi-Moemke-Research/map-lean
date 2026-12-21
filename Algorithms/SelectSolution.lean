/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CapacityGraph
public import RepairAll
public import MAP.Half
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Selecting the shortest feasible purchase

Normalize each candidate in paid-table order before comparing lengths.
The four-cut test with no half-links recognizes feasible integral
purchases. Filtering preserves the input order for breaking ties.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.EvenCuts Cslib.Multigraph Cslib.Complexity Turing.MultiTapeTM

variable (I : Input) (h : Valid I) (Y : List (List ℕ))

/-- The integral specialization of the doubled-capacity test. -/
theorem scaledTest_feasible (y : List ℕ) :
    scaledTest I y [] = true ↔ (network I h).Feasible (selection I.2.2 y) := by
  have hd : Disjoint (selection I.2.2 y) (selection I.2.2 []) := by
    simp [selection]
  rw [scaledTest_spec I y [] h hd]
  change Safe (Half.ends (network I h)) (scaledWeight I y []) 4 ↔ _
  unfold Safe Network.Feasible
  refine forall_congr' fun S => forall_congr' fun _ => ?_
  rw [Half.cap_ends]
  simp only [scaledWeight_free,scaledWeight_paid,List.not_mem_nil,ite_false,
    ← mem_selection I.2.2 y,← sum_filter,filter_mem_eq_inter,sum_const,smul_eq_mul]
  omega

theorem listedKeys_length {vs : List ℕ} {t : Table} (ht : ValidTable vs t) (y : List ℕ) :
    (listedKeys t y).length = (selection t y).card := by
  have hl := listedKeys_sublist t y
  rw [← selection_card ht (ht.1.sublist hl) (fun _ hx => hl.subset hx),selection_listedKeys]

/-- All feasible candidates, with repetitions and undeclared keys removed
within each candidate on valid inputs. -/
def feasibleSolutions : List (List ℕ) :=
  (Y.map (listedKeys I.2.2)).filter fun y => scaledTest I y []

/-- First shortest list, or the empty list when no list is available. -/
def firstShortest : List ℕ :=
  (Y.filter fun y => Y.all fun z => decide (y.length ≤ z.length)).headD []

def bestSolution : List ℕ := firstShortest (feasibleSolutions I Y)

@[fun_prop] theorem feasibleSolutions_polytime :
    ComputableInPolyTime (fun x : Input × List (List ℕ) => feasibleSolutions x.1 x.2)
      (encProd encInput (encList encNames)) (encList encNames) := by
  have hmap : ComputableInPolyTime
      (fun x : Input × List (List ℕ) => x.2.map (listedKeys x.1.2.2))
      (encProd encInput (encList encNames)) (encList encNames) := by
    have hp := ComputableInPolyTime.fst encInput (encList encNames)
    exact ComputableInPolyTime.mapWith listedKeys_polytime hp.snd'.snd'
      (ComputableInPolyTime.snd encInput (encList encNames))
  have ht : ComputableInPolyTime (fun x : Input × List ℕ => scaledTest x.1 x.2 [])
      (encProd encInput encNames) encBool :=
    scaledTest_polytime.comp (ComputableInPolyTime.id'.prod (ComputableInPolyTime.const []))
  exact ComputableInPolyTime.filterWith ht
    (ComputableInPolyTime.fst encInput (encList encNames)) hmap

@[fun_prop] theorem firstShortest_polytime :
    ComputableInPolyTime firstShortest (encList encNames) encNames := by
  unfold firstShortest
  fun_prop

@[fun_prop] theorem bestSolution_polytime :
    ComputableInPolyTime (fun x : Input × List (List ℕ) => bestSolution x.1 x.2)
      (encProd encInput (encList encNames)) encNames :=
  firstShortest_polytime.comp feasibleSolutions_polytime

theorem firstShortest_spec (hne : Y ≠ []) :
    firstShortest Y ∈ Y ∧ ∀ z ∈ Y, (firstShortest Y).length ≤ z.length := by
  let L := Y.filter fun y => Y.all fun z => decide (y.length ≤ z.length)
  have mem (y : List ℕ) : y ∈ L ↔ y ∈ Y ∧ ∀ z ∈ Y, y.length ≤ z.length := by
    simp [L]
  have h : Y.toFinset.Nonempty := by
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil Y hne
    exact ⟨y,List.mem_toFinset.mpr hy⟩
  obtain ⟨y,hy,hm⟩ := exists_min_image Y.toFinset List.length h
  have hyL := (mem y).mpr ⟨List.mem_toFinset.mp hy,
    fun z hz => hm z (List.mem_toFinset.mpr hz)⟩
  apply (mem _).mp
  change L.headD [] ∈ L
  cases hL : L with
  | nil => exact (List.ne_nil_of_mem hyL hL).elim
  | cons => exact List.mem_cons_self ..

theorem mem_feasibleSolutions {z : List ℕ} :
    z ∈ feasibleSolutions I Y ↔
      (∃ y ∈ Y, listedKeys I.2.2 y = z) ∧ (network I h).Feasible (selection I.2.2 z) := by
  rw [feasibleSolutions,List.mem_filter,List.mem_map,scaledTest_feasible I h]

theorem bestSolution_spec
    (hex : ∃ y ∈ Y, (network I h).Feasible (selection I.2.2 y)) :
    (bestSolution I Y).Nodup ∧ (∀ k ∈ bestSolution I Y, k ∈ I.2.2.map Prod.fst) ∧
      (network I h).Feasible (selection I.2.2 (bestSolution I Y)) ∧
      ∀ y ∈ Y, (network I h).Feasible (selection I.2.2 y) →
        (bestSolution I Y).length ≤ (selection I.2.2 y).card := by
  have hmem {y} (hy : y ∈ Y) (hf : (network I h).Feasible (selection I.2.2 y)) :
      listedKeys I.2.2 y ∈ feasibleSolutions I Y :=
    (mem_feasibleSolutions I h Y).mpr ⟨⟨y,hy,rfl⟩,by rwa [selection_listedKeys]⟩
  obtain ⟨a,ha,hf⟩ := hex
  obtain ⟨hs,hmin⟩ := firstShortest_spec _ (List.ne_nil_of_mem (hmem ha hf))
  obtain ⟨⟨z,_,hz⟩,hfeas⟩ := (mem_feasibleSolutions I h Y).mp hs
  have hsub : (bestSolution I Y).Sublist (I.2.2.map Prod.fst) := by
    rw [bestSolution,← hz]
    exact listedKeys_sublist _ _
  refine ⟨h.2.1.sublist hsub,fun _ hk => hsub.subset hk,hfeas,?_⟩
  intro y hy hf
  exact (hmin _ (hmem hy hf)).trans_eq (listedKeys_length h.2 y)

end MAP.Backend
