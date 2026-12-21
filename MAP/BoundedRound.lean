/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BoundedRoundHalf
public import MAP.BridgeComponents
import Mathlib.Tactic.Linarith

/-!
# Bounded prices on graphs with no fixed edges

Choose a basic point of no greater cost. The component rank bound controls
the deviation below one half. Apply both rounding arguments to the same
basic point, and take the cheaper solution.
-/

@[expose] public section
namespace MAP.BoundedPrices

open Finset MAP.BasicPoint MAP.TightRows

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : Network V F E) (x c : E → ℝ) {R : ℝ}

/-- The bounded-price guarantee assuming weighted half-integral rounding
on the same graph with the same prices. -/
theorem bounded_round (r : V) (hf : IsEmpty F) (hx : G.LPFeasible x) (hR : 1 ≤ R)
    (hc : ∀ e, 1 ≤ c e ∧ c e ≤ R) (hhalf : HalfBound G c) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (∑ e ∈ Q, c e) ≤ (2 - 6 / (13 * R + 9)) * ∑ e, c e * x e := by
  classical
  have hc0 (e : E) : 0 < c e := zero_lt_one.trans_le (hc e).1
  obtain ⟨y,hy,hs,hcost,hb⟩ := exists_basis_box G 2 r c x
    (fun e => (hc0 e).le) hx.1 ((safe_two G x).mpr hx.2)
  have hyf : G.LPFeasible y := ⟨hy,(safe_two G y).mp hs⟩
  obtain ⟨k,hrank,hcut⟩ := BridgeRank.boxed_rank G y r hf hyf hb
  obtain ⟨P,hP,hpcost⟩ := first_round y c G hyf hc0
  obtain ⟨Q,hQ,Z,hz,hqcost⟩ := second_round y c G hyf hc0 hhalf
  have hc' := combined_charge (Half.ones y) (fractional y) y c hR
    (fun e _ => (hc e).1) (fun e _ => hc e) (fun e _ => (hy e).1)
    le_rfl hrank hcut hpcost hz hqcost
  rw [value_eq_cost y c hy] at hc'
  have hpos : 0 ≤ 2 - 6 / (13 * R + 9) :=
    sub_nonneg.mpr ((div_le_iff₀ (by linarith only [hR])).mpr (by linarith only [hR]))
  have h := hc'.trans (mul_le_mul_of_nonneg_left hcost hpos)
  rcases min_le_iff.mp h with h | h
  · exact ⟨P,hP,h⟩
  · exact ⟨Q,hQ,h⟩

/-- It suffices to construct the marginal laws for leaves of the weighted
recursion up to the size of the original graph. -/
theorem bounded_round_of_leaf (r : V) (hf : IsEmpty F) (hx : G.LPFeasible x) (hR : 1 ≤ R)
    (hc : ∀ e, 1 ≤ c e ∧ c e ≤ R) {B : ℕ}
    (hbase : Weighted.LeafBound (13/16) (Weighted.size G) B) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (∑ e ∈ Q, c e) ≤ (2 - 6 / (13 * R + 9)) * ∑ e, c e * x e :=
  bounded_round G x c r hf hx hR hc (half_of_leaf G c hbase)

end MAP.BoundedPrices
