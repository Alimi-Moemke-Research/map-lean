/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceCore
public import Input
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Integer rows of the cut system

The coordinates follow the paid input table in order, preserving each
parallel copy. Free crossings contribute to the right-hand side.
-/

@[expose] public section
namespace MAP.Backend.Face

open Turing.MultiTapeTM

def cutFlag (S : List ℕ) (e : Backend.Row) : ℤ :=
  if ¬ (e.2.1 ∈ S ↔ e.2.2 ∈ S) then 1 else 0

def cutRow (I : Input) (k : ℕ) (S : List ℕ) : Row :=
  (I.2.2.map (cutFlag S), (k : ℤ) - (I.2.1.map (cutFlag S)).sum)

def cutRows (I : Input) (k : ℕ) : Set Row :=
  {r | ∃ S : List ℕ, S.toFinset.Nonempty ∧ S.toFinset ⊂ I.1.toFinset ∧ r = cutRow I k S}

theorem cutSmall (I : Input) (k : ℕ) {r : Row} (h : r ∈ cutRows I k) :
    Small I.2.2.length r.1 := by
  obtain ⟨S,_,_,rfl⟩ := h
  refine ⟨List.length_map _,?_⟩
  intro z hz
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
  unfold cutFlag
  split <;> simp

@[fun_prop] theorem cutRow_polytime :
    ComputableInPolyTime (fun x : (Input × ℕ) × List ℕ => cutRow x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNat) encNames) encRow := by
  unfold cutRow cutFlag
  fun_prop

end MAP.Backend.Face
