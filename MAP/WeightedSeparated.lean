/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedBridges

/-!
# Separated special vertices

The three-of-five coloring requires that a residual link cover at most
one of the special singleton bridge cuts.
-/

@[expose] public section
namespace MAP.Weighted
open Finset

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E]

def Separated (G : Network V F E) (T : Finset E) : Prop :=
  Matching G T ∧ ∀ a b, Special G T a → Special G T b → a ≠ b →
    Disjoint (covers G T {a}) (covers G T {b})

end MAP.Weighted
