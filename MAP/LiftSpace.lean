/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.OddEar

/-! # Vertex names and adjacency requirements for lifting odd ears -/

@[expose] public section
namespace MAP.Lift

abbrev Index (U W : Type) := U ⊕ W ⊕ (U × W)

variable {U W : Type}

def inner (u : U) : Index U W := .inl u
def outer (w : W) : Index U W := .inr (.inl w)
def pad (u : U) (w : W) : Index U W := .inr (.inr (u,w))

/-- The outer name and every possible padding name for w are unused. -/
def Fresh (S : Finset (Index U W)) (w : W) : Prop :=
  outer w ∉ S ∧ ∀ u, pad u w ∉ S

/-- An edge to a marked vertex can choose an attachment independently.
Each padding name is a twin of the corresponding inner vertex. -/
structure Space (K : SimpleGraph W) (marked : W → Prop)
    (H : SimpleGraph (Index U W)) : Prop where
  outside : ∀ a b, ¬ marked a → ¬ marked b → K.Adj a b → H.Adj (outer a) (outer b)
  attach : ∀ a b, marked a → ¬ marked b → K.Adj a b → ∃ u, H.Adj (inner u) (outer b)
  twins : ∀ u w, H.Adj (inner u) (pad u w)
  same : ∀ u w b, H.Adj (inner u) (outer b) → H.Adj (pad u w) (outer b)

end MAP.Lift
