/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SharperQuarter
public import MAP.UniformHalf
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quarter-integral rounding for a uniform cut demand

At scale four, a single pass of even-capacity rounding gives a feasible
half-integral vector for every demand q. A second pass at scale two is
available when q is even. The price comparison after preprocessing uses
the original counts of quarter-links and three-quarter-links.
-/

@[expose] public section
namespace MAP.Quarter

open Finset MAP.EvenCuts

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
    (G : Network V F E) (x : E → ℝ) {q : ℕ}

theorem uniform_preprocess_feasible (hx : G.UniformLP q x) :
    G.UniformLP q (preprocess x) := by
  unfold preprocess
  split
  · constructor
    · intro e
      unfold raiseHigh
      split
      · exact ⟨zero_le_one, le_rfl⟩
      · exact hx.1 e
    · intro S hS
      refine (hx.2 S hS).trans (add_le_add le_rfl (sum_le_sum fun e _ => ?_))
      unfold raiseHigh
      split
      · exact (hx.1 e).2
      · exact le_rfl
  · exact hx

theorem uniform_safe (hx : G.UniformLP q x) (hi : QuarterIntegral x) :
    Safe (Half.ends G) (weight x) (4 * q) := by
  intro S hS
  have hc : (4 : ℝ) * q ≤ cap (Half.ends G) (weight x) S := by
    rw [cap_decode G (weight_free x),decode_weight x hi]
    linarith only [hx.2 S hS]
  exact_mod_cast hc

variable [DecidableEq F] [DecidableEq E]

/-- Every completion of the first pass preserves feasibility, including
the unit upper bounds. The output encodes the second pass at half scale. -/
theorem uniform_finished_half (hi : QuarterIntegral x) {z : F ⊕ E → ℕ}
    (hf : Finished (Half.ends G) (weight x) z (4 * q)) :
    Half.HalfIntegral (decode z) ∧ G.UniformLP q (decode z) ∧
      ∀ i, z i = 2 * Half.weight (decode z) i := by
  obtain ⟨D,P,_,hu,_,hs,rfl⟩ := hf
  have hh := change_half x hi hu
  refine ⟨hh,⟨?_,?_⟩,change_weight x hi hu⟩
  · intro e
    rcases hh e with h | h | h <;> norm_num [h]
  · intro S hS
    have hc : (4 : ℝ) * q ≤ cap (Half.ends G) (change (weight x) D P) S := by
      exact_mod_cast hs S hS
    rw [cap_decode G (change_free x hu)] at hc
    linarith only [hc]

/-- There is a first pass at every natural demand, including odd demand. -/
theorem uniform_first_pass (hx : G.UniformLP q x) (hi : QuarterIntegral x) :
    ∃ z, Finished (Half.ends G) (weight x) z (4 * q) := by
  obtain ⟨D,P,hd,hu,hc,hs⟩ := round_even (uniform_safe G x hx hi) (dvd_mul_right 4 q)
  exact ⟨_,D,P,hd,hu,hc,hs,rfl⟩

/-- An arbitrary half-integral representation with the correct doubled
capacities gives the original price bound from the second-stage certificate. -/
theorem uniform_finished_correct (hi : QuarterIntegral x) {z : F ⊕ E → ℕ}
    (hf : Finished (Half.ends G) (weight x) z (4 * q)) {y : E → ℝ}
    (hy : Half.HalfIntegral y) (hz : ∀ e, z (.inr e) = 2 * Half.weight (F := F) y (.inr e)) :
    G.UniformLP q y ∧
      ∀ Q : Finset E, 3 * (Q.card : ℝ) ≤ 4 * (∑ e, y e) - (Half.ones y).card →
        (Q.card : ℝ) ≤ price x := by
  rw [← decode_eq_of_double hy hz]
  refine ⟨(uniform_finished_half G x hi hf).2.1,fun Q hb => ?_⟩
  obtain ⟨D,P,_,hu,hc,_,rfl⟩ := hf
  exact (round_bound x hi hu hc hb).2

/-- Rounding with no preprocessing recovers both original price branches. -/
theorem uniform_quarter_integral_bound (hq : 2 ∣ q)
    (hx : G.UniformLP q x) (hi : QuarterIntegral x) :
    ∃ Q : Finset E, G.UniformFeasible q Q ∧ (Q.card : ℝ) ≤ price x := by
  obtain ⟨z,hf⟩ := uniform_first_pass G x hx hi
  obtain ⟨hh,hy,hz⟩ := uniform_finished_half G x hi hf
  obtain ⟨Q,hQ,_,hb⟩ := Half.uniform_even_bound G (decode z) hq hy hh
  exact ⟨Q,hQ,(uniform_finished_correct G x hi hf hh (fun e => hz (.inr e))).2 Q hb⟩

/-- Raise every three-quarter entry to one precisely when their count is
smaller than the count of quarter entries. This yields the sharper bound
on the original classes for every even demand. -/
theorem sharper_uniform_quarter_integral_bound (hq : 2 ∣ q)
    (hx : G.UniformLP q x) (hi : QuarterIntegral x) :
    ∃ Q : Finset E, G.UniformFeasible q Q ∧ (Q.card : ℝ) ≤ sharperPrice x := by
  rw [← price_preprocess]
  exact uniform_quarter_integral_bound G _ hq
    (uniform_preprocess_feasible G x hx) (preprocess_integral x hi)

end MAP.Quarter
