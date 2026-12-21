/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Input
public import MAP.EvenCuts

/-! # Scaled capacities on the encoded free and paid labels -/

@[expose] public section
namespace MAP.Backend

variable (I : Input) (O H : List ℕ)

/-- Scaled capacities on the disjoint union of the two label types. -/
def scaledWeight : Entry I.2.1 ⊕ Entry I.2.2 → ℕ :=
  Sum.elim (fun _ => 2) (fun e => if e.val.1 ∈ O then 2 else if e.val.1 ∈ H then 1 else 0)

@[simp] theorem scaledWeight_free (f : Entry I.2.1) :
    scaledWeight I O H (.inl f) = 2 := rfl

@[simp] theorem scaledWeight_paid (e : Entry I.2.2) :
    scaledWeight I O H (.inr e) =
      if e.val.1 ∈ O then 2 else if e.val.1 ∈ H then 1 else 0 := rfl

end MAP.Backend
