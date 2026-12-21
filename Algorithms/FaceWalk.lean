/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceContact
public import FaceOrient

/-!
# A walk to a basic feasible point from a supplied vector

The recorded rows are the coefficient vectors of tight constraints. Each
successful iteration appends an independent equation. The checks on the
row and direction bound the representation even on malformed inputs.
-/

@[expose] public section
namespace MAP.Backend.Face

open Turing.MultiTapeTM

abbrev State := Point × List Vec
abbrev encState := encProd encPoint (encList encVec)

def accepts (n K : ℕ) (d : Vec) (r : Row) : Bool :=
  (d.length == n) && (r.1.length == n) && (r.2.natAbs ≤ K) &&
    r.1.all (fun z => decide (z.natAbs ≤ 1))

def step (sep : Point → Row) (K : ℕ) (cost : Vec) (s : State) : State :=
  let n := s.1.1.length
  let d := direction n cost s.2
  if d.isEmpty then s else
  let r := contact sep s.1 d
  if accepts n K d r then (advance s.1 d r, r.1 :: s.2) else s

def run (sep : Point → Row) (K : ℕ) (cost : Vec) (p : Point) : Point :=
  ((step sep K cost)^[p.1.length] (p,[])).1

theorem accepts_iff (n K : ℕ) (d : Vec) (r : Row) :
    accepts n K d r = true ↔ d.length = n ∧ Small n r.1 ∧ r.2.natAbs ≤ K := by
  simp only [accepts,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,Small]
  constructor
  · rintro ⟨⟨⟨hd,hr⟩,hb⟩,h⟩
    exact ⟨hd,⟨hr,fun z hz => by have := h z hz; omega⟩,hb⟩
  · rintro ⟨hd,⟨hr,h⟩,hb⟩
    exact ⟨⟨⟨hd,hr⟩,hb⟩,fun z hz => by have := h z hz; omega⟩

end MAP.Backend.Face
