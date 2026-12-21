/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleShort
public import MAP.SavingBound
import MAP.BaseCase
import Mathlib.Tactic.Linarith

/-!
# Short alternating cycles near a ratio of three halves

The estimates hold uniformly over every feasible vector of value at
most the comparison value at each index. In particular they hold for
all optimal supports at once. The one-pair case has ratio at most one,
so the sequence need not satisfy a separate size assumption.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Filter Topology MAP.Sparse Cslib.Multigraph

attribute [local instance] Sample.fv Sample.ff Sample.fe Sample.dv Sample.df Sample.de

private theorem two_pairs (s : Sample) (hp : ∀ v, (incidence s.G.free v).card = 1)
    (hi : 1 < s.optimum / s.value) : 2 ≤ Fintype.card s.F := by
  by_contra hn
  have hc := perfect_card s.G hp
  have hv := s.valid.1
  obtain ⟨Q,_,hQ,hb⟩ := s.G.two_vertices (by omega) s.valid.2.2
  have h : s.optimum ≤ s.value := (s.optimum_le Q hQ.1).trans (hb s.x s.feasible)
  exact hi.not_ge ((div_le_iff₀ s.value_pos).mpr (by rwa [one_mul]))

private theorem slack_eq (s : Sample) (hp : ∀ v, (incidence s.G.free v).card = 1) :
    s.slack = s.value - Fintype.card s.F := by
  have he : m s.G = Fintype.card s.F := by
    unfold m
    rw [perfect_card s.G hp]
    omega
  rw [Sample.slack,excess,he]
  rfl

private theorem near_estimates (s : Sample) (hp : ∀ v, (incidence s.G.free v).card = 1)
    {ε : ℝ} (hε : 0 < ε) (hi : 3 / 2 - ε / 5 < s.optimum / s.value)
    (hs : s.slack / s.value < ε / 5) {H₆ H₈ : ℕ} {L : ℝ} (hL : L ≤ s.value)
    (h₆ : s.optimum ≤ 3 / 2 * L - ((Fintype.card s.F : ℝ) + 7) / 63 +
      8 / 7 * (L - Fintype.card s.F) + 29 / 63 * H₆)
    (h₈ : s.optimum ≤ 3 / 2 * L - ((Fintype.card s.F : ℝ) + 3) / 27 +
      32 / 27 * (L - Fintype.card s.F) + 5 / 9 * H₈) :
    1 / 29 - ε ≤ (H₆ : ℝ) / s.value ∧ 1 / 15 - ε ≤ (H₈ : ℝ) / s.value := by
  rw [lt_div_iff₀ s.value_pos] at hi
  rw [div_lt_iff₀ s.value_pos,slack_eq s hp] at hs
  rw [le_div_iff₀ s.value_pos,le_div_iff₀ s.value_pos]
  have he := mul_pos hε s.value_pos
  constructor
  · linarith only [hi,hs,he,hL,h₆]
  · linarith only [hi,hs,he,hL,h₈]

private theorem eventually_packing_inputs (s : ℕ → Sample)
    (hp : ∀ i v, (incidence (s i).G.free v).card = 1)
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, 2 ≤ Fintype.card (s i).F ∧
      3 / 2 - ε / 5 < (s i).optimum / (s i).value ∧
      (s i).slack / (s i).value < ε / 5 := by
  have hn := hi.eventually_const_lt (show (1 : ℝ) < 3 / 2 by norm_num)
  have hc := hi.eventually_const_lt (show 3 / 2 - ε / 5 < 3 / 2 by linarith)
  have ht := (Saving.relative_slack s hi).eventually_lt_const (show 0 < ε / 5 by positivity)
  filter_upwards [hn,hc,ht] with i h h' h''
  exact ⟨two_pairs (s i) (hp i) h,h',h''⟩

/-- For every sufficiently late instance both normalized packing
bounds hold simultaneously for all feasible vectors of no greater
value, hence in particular for all optimal vectors. -/
theorem eventually_packing (s : ℕ → Sample)
    (hp : ∀ i v, (incidence (s i).G.free v).card = 1)
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y : (s i).E → ℝ, (s i).G.LPFeasible y →
      (∑ e, y e) ≤ (s i).value →
      1 / 29 - ε ≤ (packing (s i).G y 6 : ℝ) / (s i).value ∧
      1 / 15 - ε ≤ (packing (s i).G y 8 : ℝ) / (s i).value := by
  filter_upwards [eventually_packing_inputs s hp hi ε hε] with i h
  intro y hy hy'
  obtain ⟨Q,hQ,h₆⟩ := six_bound (s i).G y (hp i) h.1 hy
  obtain ⟨R,hR,h₈⟩ := eight_bound (s i).G y (hp i) h.1 hy
  exact near_estimates (s i) (hp i) hε h.2.1 h.2.2 hy'
    (((s i).optimum_le Q hQ).trans h₆) (((s i).optimum_le R hR).trans h₈)

/-- In particular, both bounds apply to the supplied sequence itself. -/
theorem eventually_sample_packing (s : ℕ → Sample)
    (hp : ∀ i v, (incidence (s i).G.free v).card = 1)
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop,
      1 / 29 - ε ≤ (packing (s i).G (s i).x 6 : ℝ) / (s i).value ∧
      1 / 15 - ε ≤ (packing (s i).G (s i).x 8 : ℝ) / (s i).value := by
  filter_upwards [eventually_packing s hp hi ε hε] with i h
  exact h (s i).x (s i).feasible le_rfl

end MAP.CycleJoin
