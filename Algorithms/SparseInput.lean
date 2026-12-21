/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Input
public import MAP.EvenCuts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Vertex shores represented by lists of names

Repeated names are immaterial. We count crossing edges by their labels
so parallel rows remain distinct.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset Cslib.Multigraph Turing.MultiTapeTM

def shore (I : Input) (row : List ℕ) : Finset (Vtx I) :=
  univ.filter (fun v => v.val ∈ row)

def shores (I : Input) (rows : List (List ℕ)) : Finset (Finset (Vtx I)) :=
  rows.toFinset.image (shore I)

@[simp] theorem mem_shore (I : Input) (row : List ℕ) {v : Vtx I} :
    v ∈ shore I row ↔ v.val ∈ row := by simp [shore]

@[simp] theorem mem_shores (I : Input) (rows : List (List ℕ)) {S : Finset (Vtx I)} :
    S ∈ shores I rows ↔ ∃ row ∈ rows, shore I row = S := by simp [shores]

def crosses (row : List ℕ) (e : Row) : Bool :=
  decide ((e.2.1 ∈ row ∧ e.2.2 ∉ row) ∨ (e.2.2 ∈ row ∧ e.2.1 ∉ row))

@[fun_prop] theorem crosses_polytime :
    ComputableInPolyTime (fun x : List ℕ × Row => crosses x.1 x.2)
      (encProd encNames encRow) encBool := by
  unfold crosses
  fun_prop

theorem crosses_paid (I : Input) (h : Valid I) (row : List ℕ) (e : Entry I.2.2) :
    crosses row e.val = true ↔ e ∈ edgeCut (network I h).paid (shore I row) := by
  let a : Vtx I := ⟨e.val.2.1,(h.2.2 _ e.property).1⟩
  let b : Vtx I := ⟨e.val.2.2,(h.2.2 _ e.property).2.1⟩
  have he : (network I h).paid e = s(a,b) := rfl
  simp only [crosses,decide_eq_true_eq,EvenCuts.mem_cut_of_eq he,mem_shore,a,b]

end MAP.Backend.Thin
