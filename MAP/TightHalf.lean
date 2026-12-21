/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.HalfBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree-tight solutions with few fractional incidences

Replacing all strictly fractional values by halves preserves feasibility
whenever each vertex sees an even number of strictly fractional links.
With tight singleton cuts and at most two such links per vertex this
condition holds automatically, and the replacement preserves cost.
No matching assumption on the mandatory edges is needed.
-/

@[expose] public section
namespace MAP.TightHalf

open Finset Cslib.Multigraph MAP.EvenCuts MAP.Half

variable {V F E : Type} (x : E → ℝ)

/-- The strictly fractional labels among the labels in a given set. -/
noncomputable def fractional (T : Finset E) : Finset E :=
  T.filter fun e => 0 < x e ∧ x e < 1

@[simp] theorem mem_fractional {T : Finset E} {e : E} :
    e ∈ fractional x T ↔ e ∈ T ∧ 0 < x e ∧ x e < 1 := mem_filter

/-- Keep each unit link and replace each strictly fractional value by a half. -/
noncomputable def toHalves (e : E) : ℝ :=
  if x e = 1 then 1 else if 0 < x e ∧ x e < 1 then 1 / 2 else 0

theorem toHalves_half : HalfIntegral (toHalves x) := by
  intro e
  unfold toHalves
  split_ifs <;> simp

theorem toHalves_sum (T : Finset E) :
    ∑ e ∈ T, toHalves x e =
      ((T.filter fun e => x e = 1).card : ℝ) + (fractional x T).card / 2 := by
  have he (e : E) : toHalves x e = (if x e = 1 then 1 else 0 : ℝ) +
      (if 0 < x e ∧ x e < 1 then 1 else 0 : ℝ) / 2 := by
    by_cases h : x e = 1
    · simp [toHalves,h]
    · simp only [toHalves,h,ite_false,zero_add]
      split <;> simp
  simp only [he,sum_add_distrib,div_eq_mul_inv,← sum_mul,sum_boole,fractional]

private theorem split_sum (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (T : Finset E) :
    ∑ e ∈ T, x e =
      ((T.filter fun e => x e = 1).card : ℝ) + ∑ e ∈ fractional x T, x e := by
  have he (e : E) : x e = (if x e = 1 then 1 else 0 : ℝ) +
      (if 0 < x e ∧ x e < 1 then x e else 0 : ℝ) := by
    obtain ⟨hl,hu⟩ := hx e
    rcases hl.eq_or_lt with h | h
    · simp [← h]
    rcases hu.eq_or_lt with g | g
    · simp [g]
    simp [h,g,g.ne]
  calc
    _ = ∑ e ∈ T, ((if x e = 1 then 1 else 0 : ℝ) +
        (if 0 < x e ∧ x e < 1 then x e else 0 : ℝ)) := sum_congr rfl fun e _ => he e
    _ = _ := by rw [sum_add_distrib,sum_boole,← sum_filter]; rfl

private theorem frac_range {T : Finset E} (h : (fractional x T).Nonempty) :
    0 < ∑ e ∈ fractional x T, x e ∧
    ∑ e ∈ fractional x T, x e < ((fractional x T).card : ℝ) := by
  refine ⟨sum_pos (fun e he => (mem_fractional x |>.mp he).2.1) h, ?_⟩
  calc
    _ < ∑ _e ∈ fractional x T, (1 : ℝ) := sum_lt_sum_of_nonempty h
      fun _ he => (mem_fractional x |>.mp he).2.2
    _ = _ := by simp

variable [Fintype V] [Fintype E] [DecidableEq V]

/-- Every cut meets the fractional support evenly if every singleton does. -/
theorem even_cut (ends : E → Sym2 V)
    (he : ∀ v, (fractional x (edgeCut ends {v})).card % 2 = 0)
    (S : Finset V) : (fractional x (edgeCut ends S)).card % 2 = 0 := by
  let w : E → ℕ := fun e => if 0 < x e ∧ x e < 1 then 1 else 0
  have hc (T : Finset V) : cap ends w T = (fractional x (edgeCut ends T)).card := by
    simp [cap,w,sum_boole,fractional]
  simp_rw [← hc] at he ⊢
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v T h ih =>
    have hsplit := cap_split ends w (disjoint_singleton_left.mpr h)
    rw [singleton_union] at hsplit
    have := he v
    omega

variable [Fintype F] (G : Network V F E)

/-- On a nonempty fractional part, strict upper boxes and integral fixed
capacity force at least three crossing labels in total. -/
private theorem crossing_count (hx : G.LPFeasible x) (S : Finset V)
    (hs : Cslib.WeightedCut.IsNonTrivialCut S)
    (hne : (fractional x (edgeCut G.paid S)).Nonempty) :
    2 < (edgeCut G.free S).card + ((edgeCut G.paid S).filter fun e => x e = 1).card +
      (fractional x (edgeCut G.paid S)).card := by
  have h := hx.2 S hs
  rw [split_sum x hx.1] at h
  have hb : (2 : ℝ) < ((edgeCut G.free S).card : ℝ) +
      ((edgeCut G.paid S).filter fun e => x e = 1).card +
      (fractional x (edgeCut G.paid S)).card := by
    linarith only [h, (frac_range x hne).2]
  exact_mod_cast hb

theorem toHalves_feasible (hx : G.LPFeasible x)
    (he : ∀ v, (fractional x (edgeCut G.paid {v})).card % 2 = 0) :
    G.LPFeasible (toHalves x) := by
  constructor
  · intro e
    rcases toHalves_half x e with h | h | h <;> norm_num [h]
  intro S hs
  rw [toHalves_sum]
  rcases (fractional x (edgeCut G.paid S)).eq_empty_or_nonempty with h | h
  · have hb := hx.2 S hs
    rw [split_sum x hx.1, h, sum_empty, add_zero] at hb
    simpa [h] using hb
  have hn := crossing_count x G hx S hs h
  have hp := even_cut x G.paid he S
  have hnat : 4 ≤ 2 * ((edgeCut G.free S).card +
      ((edgeCut G.paid S).filter fun e => x e = 1).card) +
      (fractional x (edgeCut G.paid S)).card := by omega
  have hr : (4 : ℝ) ≤ 2 * (((edgeCut G.free S).card : ℝ) +
      ((edgeCut G.paid S).filter fun e => x e = 1).card) +
      (fractional x (edgeCut G.paid S)).card := by exact_mod_cast hnat
  linarith only [hr]

/-- If the singleton is tight and contains any strictly fractional links,
then it has two of them and their values sum to one. -/
private theorem singleton_preserved (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (v : V) (ht : G.excess x v = 0)
    (hd : (fractional x (edgeCut G.paid {v})).card ≤ 2) :
    (fractional x (edgeCut G.paid {v})).card % 2 = 0 ∧ G.excess (toHalves x) v = 0 := by
  unfold Network.excess at ht ⊢
  rw [split_sum x hx.1] at ht
  rw [toHalves_sum]
  rcases (fractional x (edgeCut G.paid {v})).eq_empty_or_nonempty with h | h
  · simp [h] at ht ⊢
    exact ht
  have hn := crossing_count x G hx {v} (Cslib.WeightedCut.isNonTrivialCut_singleton n v) h
  have hlt : ((edgeCut G.free {v}).card : ℝ) +
      ((edgeCut G.paid {v}).filter fun e => x e = 1).card < 2 := by
    linarith only [ht,(frac_range x h).1]
  have hi : (edgeCut G.free {v}).card +
      ((edgeCut G.paid {v}).filter fun e => x e = 1).card < 2 := by exact_mod_cast hlt
  have htwo : (fractional x (edgeCut G.paid {v})).card = 2 := by omega
  have hone : (edgeCut G.free {v}).card +
      ((edgeCut G.paid {v}).filter fun e => x e = 1).card = 1 := by omega
  have hone' : ((edgeCut G.free {v}).card : ℝ) +
      ((edgeCut G.paid {v}).filter fun e => x e = 1).card = 1 := by exact_mod_cast hone
  rw [htwo]
  refine ⟨rfl, ?_⟩
  push_cast
  linarith only [hone']

/-- At the degree bound, sparse fractional incidence gives a half-integral
solution on the same labels, preserving every singleton and the objective. -/
theorem degree_tight_reduction (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (ht : ∑ e, x e = (Fintype.card V : ℝ) - Fintype.card F)
    (hd : ∀ v, (fractional x (edgeCut G.paid {v})).card ≤ 2) :
    G.LPFeasible (toHalves x) ∧ HalfIntegral (toHalves x) ∧
      (∀ v, G.excess (toHalves x) v = 0) ∧ ∑ e, toHalves x e = ∑ e, x e := by
  have hz : ∑ v, G.excess x v = 0 := by rw [G.sum_excess,ht,sub_self]
  have hv := (sum_eq_zero_iff_of_nonneg fun v _ => G.excess_nonneg n hx.2 v).mp hz
  have hs (v : V) := singleton_preserved x G n hx v (hv v (mem_univ _)) (hd v)
  have he (v : V) := (hs v).2
  refine ⟨toHalves_feasible x G hx fun v => (hs v).1, toHalves_half x, he, ?_⟩
  have hz' : ∑ v, G.excess (toHalves x) v = 0 := sum_eq_zero fun v _ => he v
  rw [G.sum_excess] at hz'
  linarith only [hz',ht]

variable [DecidableEq F] [DecidableEq E]

/-- Every vertex sees at most two strictly fractional links. Unit links
may be present as well. The bound includes the saving for all unit links. -/
theorem degree_tight_bound (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (ht : ∑ e, x e = (Fintype.card V : ℝ) - Fintype.card F)
    (hd : ∀ v, (fractional x (edgeCut G.paid {v})).card ≤ 2) :
    ∃ Q : Finset E, G.Feasible Q ∧
      3 * (Q.card : ℝ) ≤ 4 * (∑ e, x e) - (ones x).card := by
  obtain ⟨hy,hh,_,hs⟩ := degree_tight_reduction x G n hx ht hd
  obtain ⟨Q,hq,_,hb⟩ := half_integral_bound G _ hy hh
  have ho : ones (toHalves x) = ones x := by
    ext e
    rw [mem_ones,mem_ones,toHalves]
    split_ifs <;> norm_num <;> assumption
  rw [hs,ho] at hb
  exact ⟨Q,hq,hb⟩

end MAP.TightHalf
