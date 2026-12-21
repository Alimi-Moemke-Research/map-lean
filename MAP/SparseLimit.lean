/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The limit argument for sparse paid support

Fix the number of thresholds before passing to the limit along the
sequence. The term involving the excess then vanishes. The remaining
normalized error is bounded by 32 divided by the number of thresholds,
which can be made arbitrarily small.
-/

@[expose] public section
namespace MAP.Sparse

open Filter Topology

variable {I L P ξ : ℕ → ℝ} (hL : ∀ i, 0 < L i)
    (hξ : ∀ i, 0 ≤ ξ i) (ht : Tendsto (fun i => ξ i / L i) atTop (𝓝 0))
    (hb : ∀ i (n : ℕ), 0 < n →
      I i ≤ 13 / 9 * L i + P i + 32 * L i / n + 10 * 2 ^ (n + 2) * ξ i)

include hL hξ hb in
private theorem normalized_error (i n : ℕ) (hn : 0 < n) :
    max 0 (I i - (13 / 9 * L i + P i)) / L i ≤
      32 / (n : ℝ) + 10 * 2 ^ (n + 2) * (ξ i / L i) := by
  have hpos := hL i
  have hnon := hξ i
  have hmax : max 0 (I i - (13 / 9 * L i + P i)) ≤
      32 * L i / n + 10 * 2 ^ (n + 2) * ξ i :=
    max_le (by positivity) (by linarith only [hb i n hn])
  have h := div_le_div_of_nonneg_right hmax hpos.le
  rwa [add_div,div_right_comm,mul_div_assoc,div_self hpos.ne',mul_one,mul_div_assoc] at h

include hL hξ ht hb in
theorem limit_bound :
    ∃ err : ℕ → ℝ, Tendsto (fun i => err i / L i) atTop (𝓝 0) ∧
      ∀ i, I i ≤ 13 / 9 * L i + P i + err i := by
  refine ⟨fun i => max 0 (I i - (13 / 9 * L i + P i)),?_,?_⟩
  · apply tendsto_order.mpr
    constructor
    · exact fun a ha => Eventually.of_forall fun i =>
        ha.trans_le (div_nonneg (le_max_left _ _) (hL i).le)
    · intro b hb'
      have h32 : Tendsto (fun n : ℕ => (32 : ℝ) / n) atTop (𝓝 0) := by
        simpa only [mul_zero,mul_one_div] using
          tendsto_one_div_atTop_nhds_zero_nat.const_mul (32 : ℝ)
      obtain ⟨n,hn,hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
        (h32.eventually_lt_const hb')).exists
      have hlim := (tendsto_const_nhds (x := (32 : ℝ) / n)).add
        (ht.const_mul (10 * 2 ^ (n + 2)))
      rw [mul_zero,add_zero] at hlim
      filter_upwards [hlim.eventually_lt_const hsmall] with i hi
      exact (normalized_error hL hξ hb i n hn).trans_lt hi
  · intro i
    exact sub_le_iff_le_add'.mp (le_max_right _ _)

include hL in
theorem eventually_branching_of_error {err : ℕ → ℝ}
    (he : Tendsto (fun i => err i / L i) atTop (𝓝 0))
    (hu : ∀ i, I i ≤ 13 / 9 * L i + P i + err i)
    (hi : Tendsto (fun i => I i / L i) atTop (𝓝 (3 / 2)))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, 1 / 18 - ε ≤ P i / L i := by
  have ht := (hi.sub he).eventually_const_lt
    (show (3 : ℝ) / 2 - ε < 3 / 2 - 0 by linarith)
  filter_upwards [ht] with i h
  have hdiv := div_le_div_of_nonneg_right (hu i) (hL i).le
  rw [add_div,add_div,mul_div_assoc,div_self (hL i).ne',mul_one] at hdiv
  change 3 / 2 - ε < I i / L i - err i / L i at h
  linarith only [h,hdiv]

include hL hξ ht hb in
/-- Near a ratio of three halves the normalized branching term is
eventually at least one eighteenth minus any prescribed tolerance. -/
theorem eventually_branching (hi : Tendsto (fun i => I i / L i) atTop (𝓝 (3 / 2)))
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, 1 / 18 - ε ≤ P i / L i := by
  obtain ⟨err,he,hu⟩ := limit_bound hL hξ ht hb
  exact eventually_branching_of_error hL he hu hi ε hε

end MAP.Sparse
