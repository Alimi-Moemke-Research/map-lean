/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceOps
public import FaceNorm
public import FaceBisection
public import MAP.FirstContact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith

/-!
# Finding the next tight row by binary search -/

@[expose] public section
namespace MAP.Backend.Face

open Finset Mathlib.Tactic.Matrix Turing.MultiTapeTM

def scale (d : Vec) : ℕ := norm d * norm d + 1

def upper (p : Point) (d : Vec) : ℕ := scale d * (norm p.1 + 1)

def probe (p : Point) (d : Vec) (l : ℕ) : Point := move p d (scale d) l

def passes (sep : Point → Row) (p : Point) (d : Vec) (l : ℕ) : Bool :=
  let v := probe p d l
  decide (0 ≤ slack (sep v) v)

def contact (sep : Point → Row) (p : Point) (d : Vec) : Row :=
  let l := bisect (passes sep p d) (upper p d)
  sep (probe p d (l+1))

def advance (p : Point) (d : Vec) (r : Row) : Point :=
  move p d (dot r.1 d).natAbs (slack r p)

end MAP.Backend.Face
