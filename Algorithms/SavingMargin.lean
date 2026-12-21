/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SavingSolver
import Mathlib.Tactic.Linarith

/-!
# Appendix B. Retaining the sparsity correction

The quadratic coefficient uses at most 4m − 3 candidate labels. A point
of cost at most L + ε thus gives a bound in terms of L with additive
error at most 3ε and a saving of 3a² in the doubled objective.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Sparse

private theorem budget_margin {m L ε X a : ℝ} (hm : m ≤ L) (hε : 0 ≤ ε)
    (hx : X ≤ L + ε) (ha0 : 0 ≤ a) (ha : a ≤ 1) :
    2 * m + X + (1 - a) * (2 * (X - m)) + a ^ 2 * (4 * m - 3) ≤
      2 * m + L + (1 - a) * (2 * (L - m)) + a ^ 2 * (4 * L - 3) + 3 * ε := by
  linarith only [hx,mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hm (sq_nonneg a),mul_nonneg ha0 hε]

theorem solve_margin (I : Input) (h : Valid I) (p : Face.Point) (hi : (network I h).IsInstance)
    (hp : p.1.length = I.2.2.length) (hd : 0 < p.2) (h0 : ∀ e, 0 ≤ Face.decode I h p e)
    (hf : (network I h).CutBounds (Face.decode I h p)) (L ε : ℝ)
    (hm : (Sparse.m (network I h) : ℝ) ≤ L) (hε : 0 ≤ ε)
    (hcost : ∑ e, Face.decode I h p e ≤ L + ε) (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1) :
    let m := (Sparse.m (network I h) : ℝ)
    2 * ((solve (I,p)).length : ℝ) ≤
      2 * m + L + (1 - a) * (2 * (L - m)) + a ^ 2 * (4 * L - 3) + 3 * ε := by
  obtain ⟨_,_,_,hb⟩ := solve_budget I h p hi hp hd h0 hf
  exact (hb a ha).trans (budget_margin hm hε hcost ha0 ha)

end MAP.Backend.Saving
