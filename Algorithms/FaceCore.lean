/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith

/-!
# Integer coordinates for a walk to a basic feasible point

A point is a list of numerators with one common positive denominator.
A constraint is a row of integers and a lower bound. We pad short
vectors with zeros so that all algorithms are total.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset Mathlib.Tactic.Matrix Turing.MultiTapeTM

abbrev Vec := List ℤ
abbrev Point := Vec × ℕ
abbrev Row := Vec × ℤ
abbrev encVec := encList encIntBin
abbrev encPoint := encProd encVec encNat
abbrev encRow := encProd encVec encIntBin

def dot (u v : Vec) : ℤ := ListMatrix.dotProduct u.length u v

def slack (r : Row) (p : Point) : ℤ := dot r.1 p.1 - r.2 * (p.2 : ℤ)

def norm (u : Vec) : ℕ := (u.map Int.natAbs).sum

def combine (x d : Vec) (b c : ℤ) : Vec :=
  (List.range x.length).map fun i => b * x.getD i 0 + c * d.getD i 0

def move (p : Point) (d : Vec) (b : ℕ) (c : ℤ) : Point :=
  (combine p.1 d b c, b * p.2)

def Small (n : ℕ) (r : Vec) : Prop :=
  r.length = n ∧ ∀ z ∈ r, z = -1 ∨ z = 0 ∨ z = 1

def Valid (n : ℕ) (rows : Set Row) (p : Point) : Prop :=
  p.1.length = n ∧ 0 < p.2 ∧ ∀ r ∈ rows, 0 ≤ slack r p

def Separates (n : ℕ) (rows : Set Row) (sep : Point → Row) : Prop :=
  ∀ p : Point, p.1.length = n → 0 < p.2 →
    (0 ≤ slack (sep p) p ↔ ∀ r ∈ rows, 0 ≤ slack r p) ∧
    (slack (sep p) p < 0 → sep p ∈ rows)

theorem dot_eq {u v : Vec} {n : ℕ} (h : u.length = n) :
    dot u v = ∑ i : Fin n, u.getD i.val 0 * v.getD i.val 0 := by
  simp only [dot,h,ListMatrix.dotProduct_eq,_root_.dotProduct,ofList_apply]

@[simp] theorem combine_length (x d : Vec) (b c : ℤ) :
    (combine x d b c).length = x.length := by simp [combine]

theorem combine_get {x d : Vec} {b c : ℤ} {i : ℕ} (hi : i < x.length) :
    (combine x d b c).getD i 0 = b * x.getD i 0 + c * d.getD i 0 := by
  simp [combine,List.getD,hi]

end MAP.Backend.Face
