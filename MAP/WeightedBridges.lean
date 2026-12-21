/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedRecursion

/-!
# Bridge cuts of the intermediate graph

The label set T together with the mandatory labels spans a connected
graph. Each bridge cut is crossed by exactly one of these labels.
The remaining paid labels crossing it are the available covering links.
-/

@[expose] public section
namespace MAP.Weighted
open Finset Cslib.Multigraph Cslib.WeightedCut MAP.EvenCuts

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E) (T : Finset E)

def Connected : Prop := ∀ U : Finset V, IsNonTrivialCut U → 1 ≤ cutCount G T U

def Thin (U : Finset V) : Prop := IsNonTrivialCut U ∧ cutCount G T U = 1

def covers (U : Finset V) : Finset E := edgeCut G.paid U \ T

def Special (v : V) : Prop := Thin G T {v} ∧ (covers G T {v}).card = 2

structure Matching : Prop where
  root : Nonempty V → ∃ v, ¬ Special G T v
  unique : ∀ a b c e f, Special G T a → Special G T b → Special G T c →
    a ≠ b → a ≠ c → e ∈ covers G T {a} → e ∈ covers G T {b} →
    f ∈ covers G T {a} → f ∈ covers G T {c} → e = f

end MAP.Weighted
