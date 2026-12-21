/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Quarter
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Improving the quarter-integral bound by one preprocessing step

If the number of quarter-links exceeds the number of three-quarter-links,
increase all three-quarter entries to one. The original algorithm on the
chosen input attains the better of the two guarantees in a single run.
-/

@[expose] public section
namespace MAP.Quarter

open Finset

variable {V F E : Type} (G : Network V F E) (x : E → ℝ)

noncomputable def raiseHigh (e : E) : ℝ :=
  if x e = 3 / 4 then 1 else x e

theorem raiseHigh_integral (hq : QuarterIntegral x) : QuarterIntegral (raiseHigh x) := by
  intro e
  unfold raiseHigh
  split
  · exact .inr (.inr (.inr (.inr rfl)))
  · exact hq e

variable [Fintype E]

/-- The branching decision uses only the counts of the two odd classes. -/
noncomputable def preprocess : E → ℝ :=
  if (highs x).card < (lows x).card then raiseHigh x else x

theorem preprocess_integral (hq : QuarterIntegral x) : QuarterIntegral (preprocess x) := by
  unfold preprocess
  split
  · exact raiseHigh_integral x hq
  · exact hq

noncomputable def sharperPrice : ℝ :=
  ((Half.ones x).card : ℝ) + (2 : ℝ) / 3 * (Half.halves x).card +
    min ((5 : ℝ) / 9 * (lows x).card + (8 : ℝ) / 9 * (highs x).card)
        ((4 : ℝ) / 9 * (lows x).card + (highs x).card)

/-- The price never increases. -/
theorem sharperPrice_le : sharperPrice x ≤ price x := by
  unfold sharperPrice price
  refine add_le_add le_rfl (min_le_min le_rfl ?_)
  linarith only [Nat.cast_nonneg (α := ℝ) (highs x).card]

/-- Both original branches are strictly larger in the mixed regime. -/
theorem sharperPrice_lt (hpos : 0 < (highs x).card)
    (hlt : (highs x).card < (lows x).card) : sharperPrice x < price x := by
  have hp : (0 : ℝ) < (highs x).card := by exact_mod_cast hpos
  have hl : ((highs x).card : ℝ) < (lows x).card := by exact_mod_cast hlt
  unfold sharperPrice price
  refine add_lt_add_of_le_of_lt le_rfl (lt_min ?_ ?_)
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith only [hl])
  · exact lt_of_le_of_lt (min_le_right _ _) (by linarith only [hp])

/-- The old guarantee on the preprocessed input is the new price. -/
theorem price_preprocess : price (preprocess x) = sharperPrice x := by
  classical
  unfold preprocess sharperPrice
  split
  next h =>
    have hl : ((highs x).card : ℝ) < (lows x).card := by exact_mod_cast h
    have hu : Half.ones (raiseHigh x) = Half.ones x ∪ highs x := by
      ext e
      by_cases he : x e = 3 / 4 <;> simp [raiseHigh, he]
    have hd : Disjoint (Half.ones x) (highs x) := by
      refine disjoint_left.mpr fun e he hh => ?_
      rw [mem_highs,(Half.mem_ones x).mp he] at hh
      norm_num at hh
    have ha : Half.halves (raiseHigh x) = Half.halves x := by
      ext e
      by_cases he : x e = 3 / 4 <;> norm_num [raiseHigh,he]
    have hlo : lows (raiseHigh x) = lows x := by
      ext e
      by_cases he : x e = 3 / 4 <;> norm_num [raiseHigh,he]
    have hhi : highs (raiseHigh x) = ∅ := by
      ext e
      by_cases he : x e = 3 / 4 <;> norm_num [raiseHigh,he]
    rw [price,hu,card_union_of_disjoint hd,Nat.cast_add,ha,hlo,hhi,card_empty,Nat.cast_zero,
      min_eq_right (by linarith only [Nat.cast_nonneg (α := ℝ) (lows x).card]),
      min_eq_right (by linarith only [hl])]
    ring
  next h =>
    have hh : ((lows x).card : ℝ) ≤ (highs x).card := by exact_mod_cast le_of_not_gt h
    have hn := Nat.cast_nonneg (α := ℝ) (highs x).card
    rw [price,min_eq_left (by linarith only [hh,hn]),min_eq_left (by linarith only [hh])]

variable [Fintype F] [Fintype V] [DecidableEq V]

theorem preprocess_feasible (hx : G.LPFeasible x) : G.LPFeasible (preprocess x) := by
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

/-- A single call to quarter-integral rounding after preprocessing suffices,
for every graph of mandatory edges. -/
theorem sharper_quarter_integral_bound [DecidableEq F] [DecidableEq E]
    (hx : G.LPFeasible x) (hq : QuarterIntegral x) :
    ∃ Q : Finset E, G.Feasible Q ∧ (Q.card : ℝ) ≤ sharperPrice x := by
  rw [← price_preprocess]
  exact quarter_integral_bound G _ (preprocess_feasible G x hx) (preprocess_integral x hq)

end MAP.Quarter
