/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Appendix D. Threshold classes on the original labels

Mandatory edges, large links and the first purchase are fixed. A cut
of their quotient is represented by a shore with no fixed crossing.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V F E) (x : E → ℝ) (t : ℝ)

def small := univ.filter (fun e => 0 < x e ∧ x e < t)
def large := univ.filter (fun e => 1 - t ≤ x e)
def medium := univ.filter (fun e => t ≤ x e ∧ x e < 1 - t)

def weight : ℝ := ∑ e ∈ small x t, x e / t

variable [Fintype V]

def boundary (S : Finset V) := edgeCut G.paid S ∩ medium x t

def mass (S : Finset V) : ℝ := ∑ e ∈ edgeCut G.paid S ∩ small x t, x e

def fixed (A : Finset E) (S : Finset V) : ℕ :=
  (edgeCut G.free S).card + (edgeCut G.paid S ∩ (large x t ∪ A)).card

def AtThree (A : Finset E) : Prop :=
  ∀ S, IsNonTrivialCut S → fixed G x t A S = 0 → 3 ≤ (boundary G x t S).card

def Designated (A : Finset E) (S : Finset V) : Prop :=
  IsNonTrivialCut S ∧ fixed G x t A S = 0 ∧ (boundary G x t S).card = 3 ∧ mass G x t S < t / 2

def degree (v : V) := ((incidence G.paid v).filter (fun e => 0 < x e)).card

def count (C : Finset E) (v : V) := (incidence G.paid v ∩ C).card

def Regular (v : V) : Prop :=
  degree G x v ≤ 2 ∧
    (((incidence G.free v).card = 1 ∧
      ((count G (medium x t) v = 2 ∧ count G (large x t) v = 0) ∨
       (count G (medium x t) v = 0 ∧ count G (large x t) v = 1))) ∨
     ((incidence G.free v).card = 0 ∧
      count G (medium x t) v = 0 ∧ count G (large x t) v = 2))

def irregular : Finset V := by
  classical
  exact univ.filter (fun v => ¬ Regular G x t v)

def N : ℕ := ((irregular G x t).filter fun v => degree G x v ≤ 2).card
def P : ℕ := ∑ v, (degree G x v - 2)
def m (_ : Network V F E) : ℕ := Fintype.card V - Fintype.card F
def excess : ℝ := (∑ e, x e) - m G

@[simp] theorem mem_irregular {v : V} : v ∈ irregular G x t ↔ ¬ Regular G x t v := by
  classical
  simp [irregular]

end MAP.Sparse
