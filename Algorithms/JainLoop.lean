/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceFrozen
public import FaceWalk

/-!
# Iterative rounding on the original label set

We preserve the integral coordinates of the current vector when moving
to a basic point. At each iteration, all coordinates at least one half
are raised to one. The final list of keys follows paid-table order.
-/

@[expose] public section
namespace MAP.Backend.Face

open Turing.MultiTapeTM

abbrev Job := (Input × ℕ) × Vec
abbrev encJob := encProd (encProd encInput encNat) encVec

def pinned (j : Job) (p : Point) : Point :=
  run (freeze (j.1,p)) (limit (j.1,true)) j.2 p

def up (b : ℕ) (z : ℤ) : ℤ :=
  if (b : ℤ) ≤ 2 * z then b else if 0 ≤ z then z else 0

def roundUp (p : Point) : Point := (p.1.map (up p.2),p.2)

def roundStep (j : Job) (p : Point) : Point := roundUp (pinned j p)

def integral (j : Job) (p : Point) : Point := (roundStep j)^[p.1.length] p

def chosen (t : Table) (p : Point) : List ℕ :=
  ((t.zip p.1).filter (fun a => decide (a.2 = (p.2 : ℤ)))).map fun a => a.1.1

def jain (z : Job × Point) : List ℕ := chosen z.1.1.1.2.2 (integral z.1 z.2)

end MAP.Backend.Face
