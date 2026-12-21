/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.JoinDominantContract
public import MAP.JoinDominantGlue
public import MAP.JoinDominantLeaf
public import MAP.JoinBasic

/-!
# Decomposing points satisfying the odd-cut inequalities

First reduce to boxed basic points. An unsplittable basic point is
integral. Otherwise the two contracted instances have fewer vertices,
and their laws agree on the distribution of the one selected boundary
label. Coupling on that label preserves every original marginal.
-/

@[expose] public section
namespace MAP.Join

open Finset
open MAP.Weighted (keep)

variable {E : Type} [Fintype E] [DecidableEq E]

private theorem recurse (n : ℕ) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : E → Sym2 V) (T : Finset V) (x : E → ℝ),
      Fintype.card V = n → T.card % 2 = 0 →
      (∀ e, 0 ≤ x e ∧ x e ≤ 1) → Safe G T x → HasLaw G T x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G T x hn hT hx hs
    apply lift_basic G T x hx hs
    intro y hy hf hb
    by_cases h : ∃ S, Split G T y S
    · obtain ⟨S,h⟩ := h
      have child (U : Finset V) (ho : (U ∩ T).card % 2 = 1) (hu : 2 ≤ Uᶜ.card) :
          HasLocalLaw G T y U := by
        apply child_law G T U y
        exact ih _ ((child_smaller U hu).trans_eq hn) _ (Sym2.map (keep U) ∘ G)
          (terminals T U) y rfl (terminals_even T U ho) hy (child_safe G T U y ho hf)
      exact h.glue hT (child S h.odd h.right)
        (child Sᶜ (odd_compl T hT h.odd) (by simpa using h.left))
    exact leaf G T y hT hy hf hb (not_exists.mp h)

/-- Every feasible boxed vector is a convex combination of incidence
vectors of labelled sets meeting every odd cut. -/
theorem exists_law {V : Type} [Fintype V] [DecidableEq V]
    (G : E → Sym2 V) (T : Finset V) (x : E → ℝ) (hT : T.card % 2 = 0)
    (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (hs : Safe G T x) : HasLaw G T x :=
  recurse _ V G T x rfl hT hx hs

end MAP.Join
