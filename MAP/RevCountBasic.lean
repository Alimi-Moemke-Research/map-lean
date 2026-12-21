/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Assignment

/-!
# Representatives and matching edges across a contraction

Each matching edge across a set R is counted at its endpoint in R.
-/

@[expose] public section
namespace MAP.RevCount

open Finset

variable {V U : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
  {π : U → V} {X : Finset V} {R : Finset U} {M : Finset (Sym2 U)} {x : U}

/-- All representatives of a given set. -/
def reps (π : U → V) (X : Finset V) : Finset U :=
  univ.filter fun x => π x ∈ X

omit [DecidableEq U] in
@[simp] theorem mem_reps : x ∈ reps π X ↔ π x ∈ X := by simp [reps]

/-- Endpoints in R matched to a vertex outside R. -/
def cross (M : Finset (Sym2 U)) (R : Finset U) : Finset U :=
  R.filter fun x => ∃ y ∉ R, s(x,y) ∈ M

@[simp] theorem mem_cross : x ∈ cross M R ↔ x ∈ R ∧ ∃ y ∉ R, s(x,y) ∈ M :=
  mem_filter

end MAP.RevCount
