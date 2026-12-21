/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Input

/-!
# Weighted graphs on binary vertex names

Each row gives a capacity and two endpoints. Repeated rows represent
separate edges. Loops never contribute to a cut.
-/

@[expose] public section
namespace MAP.Backend.WCut

open Cslib.Complexity Turing.MultiTapeTM

abbrev WEdge := ℕ × ℕ × ℕ
abbrev WGraph := List ℕ × List WEdge
abbrev encWEdge := encProd encNat (encProd encNat encNat)
abbrev encWGraph := encProd encNames (encList encWEdge)

def capacity (es : List WEdge) (S : Finset ℕ) : ℕ :=
  (es.map fun e => if ¬ (e.2.1 ∈ S ↔ e.2.2 ∈ S) then e.1 else 0).sum

def SafeAt (G : WGraph) (k : ℕ) : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → S ⊂ G.1.toFinset → k ≤ capacity G.2 S

def WellFormed (G : WGraph) : Prop :=
  ∀ e ∈ G.2, e.2.1 ∈ G.1 ∧ e.2.2 ∈ G.1

def attach (es : List WEdge) (P : List ℕ) (v : ℕ) : ℕ :=
  (es.map fun e => if (e.2.1 = v ∧ e.2.2 ∈ P) ∨ (e.2.2 = v ∧ e.2.1 ∈ P)
    then e.1 else 0).sum

def capacityList (es : List WEdge) (xs : List ℕ) : ℕ :=
  (es.map fun e => if ¬ (e.2.1 ∈ xs ↔ e.2.2 ∈ xs) then e.1 else 0).sum

@[simp] theorem capacityList_eq (es : List WEdge) (xs : List ℕ) :
    capacityList es xs = capacity es xs.toFinset := by
  simp only [capacityList,capacity,List.mem_toFinset]

end MAP.Backend.WCut
