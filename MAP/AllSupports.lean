/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SharpSparse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Branching simultaneously on all optimal supports

At each index take the least integer branching count among feasible
vectors no more expensive than the comparison vector. The finite estimate
increases with the comparison value, so the error term is uniform over
these supports.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Filter Topology
attribute [local instance] Sample.fv Sample.ff Sample.fe Sample.dv Sample.df Sample.de

private theorem least_branching (s : Sample) :
    ∃ b : ℕ, (∀ y : s.E → ℝ, s.G.LPFeasible y → (∑ e, y e) ≤ s.value → b ≤ P s.G y) ∧
      ∀ n : ℕ, 0 < n → s.optimum ≤ 13 / 9 * s.value + ((b : ℝ) - s.unmatched) / 3 +
        32 * s.value / n + 10 * 2 ^ (n + 2) * s.slack := by
  classical
  have he : ∃ k : ℕ, ∃ x : s.E → ℝ,
      s.G.LPFeasible x ∧ (∑ e, x e) ≤ s.value ∧ P s.G x = k :=
    ⟨_,s.x,s.feasible,le_rfl,rfl⟩
  refine ⟨Nat.find he,fun y hy h => Nat.find_min' he ⟨y,hy,h,rfl⟩,?_⟩
  intro n hn
  obtain ⟨x,hx,hv,hk⟩ := Nat.find_spec he
  obtain ⟨Q,hQ,hb⟩ := sharp_finite_bound s.valid hx hn
  rw [hk] at hb
  have ht := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv
    (by norm_num : (0 : ℝ) ≤ 32)) (Nat.cast_nonneg (α := ℝ) n)
  have he' : excess s.G x ≤ s.slack := by
    change (∑ e, x e) - m s.G ≤ s.value - m s.G
    linarith only [hv]
  have hs := mul_le_mul_of_nonneg_left he' (by positivity : (0 : ℝ) ≤ 10 * 2 ^ (n + 2))
  unfold Sample.unmatched
  linarith only [s.optimum_le Q hQ,hb,hv,ht,hs]

/-- The index after which the estimate holds is independent of the
choice of optimal vector. In fact all cheaper feasible vectors qualify. -/
theorem all_supports_branching (s : ℕ → Sample)
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y : (s i).E → ℝ, (s i).G.LPFeasible y → (∑ e, y e) ≤ (s i).value →
      (s i).unmatched + (1 / 6 - ε) * (s i).value ≤ P (s i).G y := by
  choose b hmin hb using fun i => least_branching (s i)
  have he := eventually_branching (P := fun i => ((b i : ℝ) - (s i).unmatched) / 3)
    (fun i => (s i).value_pos) (fun i => (s i).slack_nonneg) (Saving.relative_slack s hi)
    hb hi (ε/3) (by positivity)
  filter_upwards [he] with i h
  intro y hy hv
  rw [le_div_iff₀ (s i).value_pos] at h
  exact le_trans (by linarith only [h] : _ ≤ (b i : ℝ)) (Nat.cast_le.mpr (hmin i y hy hv))

end MAP.Sparse
