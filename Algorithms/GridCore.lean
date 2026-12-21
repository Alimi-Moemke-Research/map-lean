/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceCuts
public import Mathlib.Logic.Function.Iterate

/-!
# An additive approximation on an integer grid

The two vectors record the current point and the cheapest feasible point
encountered so far, with a fixed common denominator. A violated cut raises
its paid coordinates by one. At a feasible point, the next trial lowers
each positive coordinate by one.
-/

@[expose] public section
namespace MAP.Backend.Grid

variable (I : Input)

def N : ℕ := I.2.2.length + 1

def D : ℕ := 256 * (N I) ^ 4

def fuel : ℕ := N I * ((D I + N I) * N I) ^ 2 + 1

abbrev State := Face.Vec × Face.Vec

def start : State :=
  (I.2.2.map fun _ => 0, I.2.2.map fun _ => (D I : ℤ))

def lower (v : Face.Vec) : Face.Vec :=
  v.map fun z => max (z - 1) 0

def step (s : State) : State :=
  let r := Face.cutSep I 2 (s.1,D I)
  if Face.slack r (s.1,D I) < 0 then (Face.combine s.1 r.1 1 1,s.2)
  else (lower s.1, if s.1.sum ≤ s.2.sum then s.1 else s.2)

def approx : Face.Point :=
  (((step I)^[fuel I] (start I)).2,D I)

theorem N_pos : 0 < N I := Nat.succ_pos _

theorem D_pos : 0 < D I := Nat.mul_pos (by decide) (Nat.pow_pos (N_pos I))

theorem cutSep_small (v : Face.Vec) :
    ∀ a ∈ (Face.cutSep I 2 (v,D I)).1, a = 0 ∨ a = 1 := by
  dsimp only [Face.cutSep]
  split
  · simp
  intro a ha
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  unfold Face.cutFlag
  split <;> simp

end MAP.Backend.Grid
