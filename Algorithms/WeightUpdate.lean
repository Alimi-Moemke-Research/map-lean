/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WeightTrials
public import WeightChange
public import MAP.RoundMove
public import HalfState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Accumulating disjoint changes to binary capacities

A state records all labels rounded down and all labels rounded up so far.
A new trial uses only labels still odd, so it is disjoint from both lists.
Reading the result in table order bounds the size of every state.
-/

@[expose] public section
namespace MAP.Backend.WCut

open Finset MAP.EvenCuts Cslib.Complexity Turing.MultiTapeTM

def extend (t : Table) (s r : HalfState) : HalfState :=
  (listedKeys t (s.1 ++ r.1),listedKeys t (s.2 ++ r.2))

def Legal (t : Table) (W : Weights) (s : HalfState) : Prop :=
  Disjoint (selection t s.1) (selection t s.2) ∧
  selection t s.1 ∪ selection t s.2 ⊆ candidates (current t W ([],[]))

@[fun_prop] theorem extend_polytime :
    ComputableInPolyTime (fun x : (Table × HalfState) × HalfState =>
      extend x.1.1 x.1.2 x.2)
      (encProd (encProd encTable encHalfState) encHalfState) encHalfState := by
  unfold extend
  fun_prop

variable (t : Table) (W : Weights) (s r : HalfState)

theorem extend_sublist :
    (extend t s r).1.Sublist (t.map Prod.fst) ∧ (extend t s r).2.Sublist (t.map Prod.fst) :=
  ⟨listedKeys_sublist _ _,listedKeys_sublist _ _⟩

theorem extend_down :
    selection t (extend t s r).1 = selection t s.1 ∪ selection t r.1 := by
  simp only [extend,selection_listedKeys,selection_append]

theorem extend_up :
    selection t (extend t s r).2 = selection t s.2 ∪ selection t r.2 := by
  simp only [extend,selection_listedKeys,selection_append]

theorem current_nil :
    current t W ([],[]) = fun e => lookupW W e.val.1 := by
  funext e
  simp [current,value]

theorem current_eq :
    current t W s = change (current t W ([],[])) (selection t s.1) (selection t s.2) := by
  rw [current_nil]
  funext e
  simp only [current,value,change,mem_selection]

private theorem selection_nil : selection t [] = ∅ := by
  ext
  simp

theorem Legal.nil : Legal t W ([],[]) := by
  simp [Legal,selection_nil]

theorem current_extend_nil : current t W (extend t s ([],[])) = current t W s := by
  rw [current_eq t W (extend _ _ _),current_eq t W s,extend_down,extend_up]
  simp only [selection_nil,union_empty]

variable {vs : List ℕ} {t W s r}

theorem Legal.extend_nil (hl : Legal t W s) : Legal t W (extend t s ([],[])) := by
  simpa only [Legal,extend_down,extend_up,selection_nil,union_empty] using hl

/-- Only candidates not yet rounded are available in the next trial. -/
theorem Legal.candidates (hl : Legal t W s) :
    candidates (current t W s) =
      candidates (current t W ([],[])) \ (selection t s.1 ∪ selection t s.2) := by
  rw [current_eq]
  exact candidates_change _ _ _ (subset_union_left.trans hl.2) (subset_union_right.trans hl.2)

private theorem trial_fresh (h : ValidTable vs t) (hl : Legal t W s)
    (hr : r ∈ trials (oddKeys t W s)) :
    Disjoint (selection t s.1 ∪ selection t s.2) (selection t r.1 ∪ selection t r.2) ∧
    selection t r.1 ∪ selection t r.2 ⊆ candidates (current t W ([],[])) ∧
    Disjoint (selection t r.1) (selection t r.2) := by
  obtain ⟨hd,hp,hdis,_⟩ := weight_trials_sound h W s
    (show (r.1,r.2) ∈ trials (oddKeys t W s) from hr)
  have he := union_subset hd hp
  rw [hl.candidates] at he
  exact ⟨disjoint_left.mpr fun _ hs ha => (mem_sdiff.mp (he ha)).2 hs,
    fun _ ha => (mem_sdiff.mp (he ha)).1,hdis⟩

theorem Legal.extend (h : ValidTable vs t) (hl : Legal t W s)
    (hr : r ∈ trials (oddKeys t W s)) : Legal t W (extend t s r) := by
  obtain ⟨hf,hs,hd⟩ := trial_fresh h hl hr
  rw [Legal,extend_down,extend_up]
  constructor
  · exact disjoint_union_left.mpr
      ⟨disjoint_union_right.mpr ⟨hl.1,hf.mono subset_union_left subset_union_right⟩,
       disjoint_union_right.mpr ⟨hf.symm.mono subset_union_left subset_union_right,hd⟩⟩
  · exact union_subset
      (union_subset (subset_union_left.trans hl.2) (subset_union_left.trans hs))
      (union_subset (subset_union_right.trans hl.2) (subset_union_right.trans hs))

/-- The state after a trial decodes to the abstract one-step change. -/
theorem current_extend (h : ValidTable vs t) (hl : Legal t W s)
    (hr : r ∈ trials (oddKeys t W s)) :
    current t W (extend t s r) =
      change (current t W s) (selection t r.1) (selection t r.2) := by
  rw [current_eq t W (extend _ _ _),current_eq t W s,extend_down,extend_up,
    change_union _ (trial_fresh h hl hr).1]

end MAP.Backend.WCut
