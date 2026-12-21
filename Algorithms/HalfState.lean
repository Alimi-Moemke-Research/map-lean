/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScaledWeight
public import MoveLabels
public import RepairAll
public import MAP.RoundMove
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Updating the lists of ones and halves

Each trial deletes some half-links and promotes others to one. The new
lists are read in paid-table order. This bounds both lists on every input,
including malformed inputs and trials.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.EvenCuts Cslib.Complexity Turing.MultiTapeTM

abbrev HalfState := List ℕ × List ℕ
abbrev encHalfState := encProd encNames encNames

variable (I : Input) (s trial : HalfState)

/-- No paid label occurs as both a one and a half. -/
def cleanHalf : Prop := Disjoint (selection I.2.2 s.1) (selection I.2.2 s.2)

/-- The trial lists are the keys rounded down and the keys rounded up. -/
def updateHalf : HalfState :=
  (listedKeys I.2.2 (s.1 ++ trial.2),
   listedKeys I.2.2 (s.2.filter fun i => decide (i ∉ trial.1 ∧ i ∉ trial.2)))

theorem updateHalf_sublist :
    (updateHalf I s trial).1.Sublist (I.2.2.map Prod.fst) ∧
    (updateHalf I s trial).2.Sublist (I.2.2.map Prod.fst) :=
  ⟨listedKeys_sublist _ _,listedKeys_sublist _ _⟩

@[fun_prop] theorem updateHalf_polytime :
    ComputableInPolyTime (fun x : (Input × HalfState) × HalfState =>
      updateHalf x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encHalfState) encHalfState) encHalfState := by
  unfold updateHalf
  fun_prop

theorem updateHalf_ones :
    selection I.2.2 (updateHalf I s trial).1 =
      selection I.2.2 s.1 ∪ selection I.2.2 trial.2 := by
  simp only [updateHalf,selection_listedKeys,selection_append]

theorem updateHalf_halves :
    selection I.2.2 (updateHalf I s trial).2 =
      selection I.2.2 s.2 \ (selection I.2.2 trial.1 ∪ selection I.2.2 trial.2) := by
  simp only [updateHalf,selection_listedKeys]
  ext e
  simp [not_or]

variable {I s} in
theorem cleanHalf_update (hc : cleanHalf I s) (trial : HalfState) :
    cleanHalf I (updateHalf I s trial) := by
  rw [cleanHalf,updateHalf_ones,updateHalf_halves]
  refine disjoint_left.mpr fun e he hh => ?_
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hh
  exact (mem_union.mp he).elim (fun h => disjoint_left.mp hc h h₁)
    (fun h => h₂ (mem_union_right _ h))

private theorem mem_updateHalf_ones (e : Entry I.2.2) :
    e.val.1 ∈ (updateHalf I s trial).1 ↔ e.val.1 ∈ s.1 ∨ e.val.1 ∈ trial.2 := by
  rw [← mem_selection I.2.2 _ (e := e),updateHalf_ones,mem_union,mem_selection,mem_selection]

private theorem mem_updateHalf_halves (e : Entry I.2.2) :
    e.val.1 ∈ (updateHalf I s trial).2 ↔
      e.val.1 ∈ s.2 ∧ e.val.1 ∉ trial.1 ∧ e.val.1 ∉ trial.2 := by
  rw [← mem_selection I.2.2 _ (e := e),updateHalf_halves,mem_sdiff,mem_union,not_or]
  simp only [mem_selection]

/-- The empty trial normalizes both lists without changing any capacity. -/
theorem scaledWeight_updateHalf_nil :
    scaledWeight I (updateHalf I s ([],[])).1 (updateHalf I s ([],[])).2 =
      scaledWeight I s.1 s.2 := by
  funext e
  cases e with
  | inl f => rfl
  | inr e =>
    simp [scaledWeight_paid,mem_updateHalf_ones,mem_updateHalf_halves]

variable {I s trial}

/-- A trial on the current halves changes each scaled weight by exactly the
amount specified by the corresponding move. -/
theorem scaledWeight_updateHalf (hc : cleanHalf I s) (ht : trial ∈ trials s.2) :
    scaledWeight I (updateHalf I s trial).1 (updateHalf I s trial).2 =
      change (scaledWeight I s.1 s.2) (paidSet I trial.1) (paidSet I trial.2) := by
  obtain ⟨_,_,hd,hp,hdis,_⟩ := trials_sound (D := trial.1) (P := trial.2) ht
  funext i
  cases i with
  | inl f => simp [change]
  | inr e =>
    have hnot (hh : e.val.1 ∈ s.2) : e.val.1 ∉ s.1 := fun ho =>
      disjoint_left.mp hc ((mem_selection _ _).mpr ho) ((mem_selection _ _).mpr hh)
    simp only [change,mem_paidSet,scaledWeight_paid,mem_updateHalf_ones,mem_updateHalf_halves]
    by_cases h : e.val.1 ∈ trial.1
    · have h' : e.val.1 ∉ trial.2 := fun he =>
        disjoint_left.mp hdis (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr he)
      simp [h,h',hd h,hnot (hd h)]
    by_cases h' : e.val.1 ∈ trial.2
    · simp [h,h',hp h',hnot (hp h')]
    simp [h,h']

end MAP.Backend
