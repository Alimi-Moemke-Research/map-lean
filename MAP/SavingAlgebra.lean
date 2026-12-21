/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseSequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimizing the saving in Appendix B

A tangent inequality charges each purchase against its internal mass
and the number of labels in its boundary. Optimizing the common slope
gives the quadratic saving. Consequently the relative slack tends to
zero along a sequence whose ratio approaches three halves.
-/

@[expose] public section
namespace MAP.Saving

open Filter Topology MAP.Sparse

theorem tangent {a p s : ℝ} (hs : 0 < s) (hp : 1 ≤ s * p) :
    2 * a ≤ p + a ^ 2 * s := by
  by_contra! h
  have ht := mul_lt_mul_of_pos_left h hs
  linarith only [ht,hp,sq_nonneg (a * s - 1)]

theorem optimize {m L q : ℝ} (hm : 0 ≤ m) (hL : 0 < L) (hle : m ≤ L)
    (h : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      2 * q ≤ 2 * m + L + (1 - a) * (2 * (L - m)) + a ^ 2 * (4 * L)) :
    q ≤ 3 * L / 2 - (L - m) ^ 2 / (8 * L) := by
  let a := (L - m) / (4 * L)
  have hd : 0 < 4 * L := by positivity
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hle) hd.le
  have ha' : a ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hm,hL])
  have he : a * (4 * L) = L - m := div_mul_cancel₀ _ hd.ne'
  have hs : (L - m) ^ 2 / (8 * L) = a * (L - m) / 2 := by
    refine (div_eq_iff (by positivity : 8 * L ≠ 0)).mpr ?_
    linarith only [congrArg (fun z : ℝ => z * (L - m)) he]
  rw [hs]
  linarith only [h a ha ha',congrArg (fun z : ℝ => a * z) he]

theorem normalized_of_slack {L ξ q α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (hξ : α * L ≤ ξ)
    (h : q ≤ 3 * L / 2 - ξ ^ 2 / (8 * L)) :
    q ≤ (3 / 2 - α ^ 2 / 8) * L := by
  have he : (α * L) ^ 2 / (8 * L) = α ^ 2 / 8 * L := by
    apply (div_eq_iff (by positivity : 8 * L ≠ 0)).mpr
    ring
  have hsq := pow_le_pow_left₀ (mul_nonneg hα hL.le) hξ 2
  have hdiv := div_le_div_of_nonneg_right hsq (show 0 ≤ 8 * L by positivity)
  linarith only [h,he,hdiv]

theorem normalized {m L q α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (hξ : α * L ≤ L - m)
    (h : q ≤ 3 * L / 2 - (L - m) ^ 2 / (8 * L)) :
    q ≤ (3 / 2 - α ^ 2 / 8) * L :=
  normalized_of_slack hL hα hξ h

theorem slack_limit (s : ℕ → Sample)
    (hs : ∀ i, (s i).optimum ≤ 3 * (s i).value / 2 - (s i).slack ^ 2 / (8 * (s i).value))
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2))) :
    Tendsto (fun i => (s i).slack / (s i).value) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun i =>
      ha.trans_le (div_nonneg (s i).slack_nonneg (s i).value_pos.le)
  · intro b hb
    have ht := hi.eventually_const_lt (show 3 / 2 - b ^ 2 / 8 < 3 / 2 from
      sub_lt_self _ (by positivity))
    filter_upwards [ht] with i h
    by_contra! hle
    have hv := (s i).value_pos
    exact h.not_ge ((div_le_iff₀ hv).mpr
      (normalized_of_slack hv hb.le ((le_div_iff₀ hv).mp hle) (hs i)))

end MAP.Saving
