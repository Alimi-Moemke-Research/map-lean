/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseSequence
public import MAP.Near
import Mathlib.Tactic.Linarith

/-!
# Necessary conditions near a ratio of three halves

The strict integral bound forces the LP values to diverge. For every
sequence of feasible boxed vectors whose ratios approach three halves,
the finite inequalities of Appendix C force a lower bound on the net
distance term and on the number of coordinates strictly between zero
and one half.
-/

@[expose] public section
namespace MAP.Near

open Finset Filter Topology MAP.Sparse

attribute [local instance] Sample.fv Sample.ff Sample.fe Sample.dv Sample.df Sample.de

variable (s : ℕ → Sample)
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2)))
    (hs : ∀ i, 2 * (s i).optimum + 1 ≤ 3 * (s i).value)

include hi hs in
theorem value_atTop : Tendsto (fun i => (s i).value) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  let c := max b 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  have hc' : 0 < 2 * c := by positivity
  have ht := hi.eventually_const_lt (show 3 / 2 - 1 / (2 * c) < 3 / 2 from
    sub_lt_self _ (one_div_pos.mpr hc'))
  filter_upwards [ht] with i h
  have h' := (lt_div_iff₀ (s i).value_pos).mp h
  simp only [sub_mul,div_mul_eq_mul_div,one_mul] at h'
  have hu : 1 / 2 < (s i).value / (2 * c) := by linarith only [h',hs i]
  exact (le_max_left b 1).trans (show c ≤ (s i).value by
    linarith only [(lt_div_iff₀ hc').mp hu])

include hi in
theorem eventually_necessary_mul (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, (1 / 8 - ε) * (s i).value ≤ D (s i).x - B (s i).x ∧
      (1 / 2 - ε) * (s i).value ≤
        ((univ.filter fun e => 0 < (s i).x e ∧ (s i).x e < 1 / 2).card : ℝ) := by
  have ht := hi.eventually_const_lt (show 3 / 2 - ε / 3 < 3 / 2 by linarith)
  filter_upwards [ht] with i h
  have h' := (lt_div_iff₀ (s i).value_pos).mp h
  obtain ⟨hd,hc⟩ := necessary (s i).G (s i).x (s i).feasible (s i).optimum (s i).optimum_le
  change 3 / 4 * (s i).optimum - (s i).value ≤ _ at hd
  change 3 * (s i).optimum - 4 * (s i).value ≤ _ at hc
  constructor
  · linarith only [hd,h',mul_pos hε (s i).value_pos]
  · linarith only [hc,h']

include hi in
theorem eventually_necessary (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, 1 / 8 - ε ≤ (D (s i).x - B (s i).x) / (s i).value ∧
      1 / 2 - ε ≤
        ((univ.filter fun e => 0 < (s i).x e ∧ (s i).x e < 1 / 2).card : ℝ) / (s i).value := by
  filter_upwards [eventually_necessary_mul s hi ε hε] with i h
  exact ⟨(le_div_iff₀ (s i).value_pos).mpr h.1,(le_div_iff₀ (s i).value_pos).mpr h.2⟩

include hi hs in
theorem necessary_sequence :
    Tendsto (fun i => (s i).value) atTop atTop ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      1 / 8 - ε ≤ (D (s i).x - B (s i).x) / (s i).value ∧
      1 / 2 - ε ≤
        ((univ.filter fun e => 0 < (s i).x e ∧ (s i).x e < 1 / 2).card : ℝ) / (s i).value :=
  ⟨value_atTop s hi hs,eventually_necessary s hi⟩

end MAP.Near
