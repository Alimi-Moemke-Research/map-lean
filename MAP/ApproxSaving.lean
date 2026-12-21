/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SavingAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix B. Absorbing the error of a finite grid

For a gap of at least one quarter, the optimizing slope is at least 1/(16N).
The three missing labels in the boundary estimate therefore cover the
additive error of the grid. For a smaller gap, integrality of the
purchase count and the block count gives the stronger bound 2q ≤ 3m.
-/

@[expose] public section
namespace MAP.Saving

theorem optimize_approx {m L q N : ℝ} (hm : 0 ≤ m) (hL : 0 < L)
    (hN : 1 ≤ N) (hle : L ≤ N) (hgap : 1 / 4 ≤ L - m)
    (h : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → 2 * q ≤
      2 * m + L + (1 - a) * (2 * (L - m)) + a ^ 2 * (4 * L - 3) + 3 / (256 * N ^ 2)) :
    q ≤ 3 * L / 2 - (L - m) ^ 2 / (8 * L) := by
  let a := (L - m) / (4 * L)
  have hd : 0 < 4 * L := by positivity
  have ha : 0 ≤ a := div_nonneg (by linarith only [hgap]) hd.le
  have ha' : a ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hm,hL])
  have he : a * (4 * L) = L - m := div_mul_cancel₀ _ hd.ne'
  have hmin : 1 ≤ a * (16 * N) := by
    linarith only [hgap,he,mul_le_mul_of_nonneg_left hle ha]
  have herr : 3 / (256 * N ^ 2) ≤ 3 * a ^ 2 := by
    apply (div_le_iff₀ (by positivity : 0 < 256 * N ^ 2)).mpr
    linarith only [pow_le_pow_left₀ zero_le_one hmin 2]
  have hs : (L - m) ^ 2 / (8 * L) = a * (L - m) / 2 := by
    apply (div_eq_iff (by positivity : 8 * L ≠ 0)).mpr
    linarith only [congrArg (fun z : ℝ => z * (L - m)) he]
  rw [hs]
  linarith only [h a ha ha',herr,congrArg (fun z : ℝ => a * z) he]

theorem integral_suffices {m q : ℕ} {L N : ℝ} (hL : 0 < L) (hm : (m : ℝ) ≤ L)
    (hN : 1 ≤ N) (hgap : L - m ≤ 1 / 4)
    (hq : 2 * (q : ℝ) ≤ 3 * L + 3 / (256 * N ^ 2)) :
    (q : ℝ) ≤ 3 * L / 2 - (L - m) ^ 2 / (8 * L) := by
  have herr : 3 / (256 * N ^ 2) ≤ 3 / 256 := by
    apply (div_le_iff₀ (by positivity : 0 < 256 * N ^ 2)).mpr
    linarith only [pow_le_pow_left₀ zero_le_one hN 2]
  have hlt : 2 * (q : ℝ) < 3 * (m : ℝ) + 1 := by linarith only [hgap,hq,herr]
  have hint : 2 * q < 3 * m + 1 := by exact_mod_cast hlt
  have hb : 2 * (q : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hint
  have hs : (L - m) ^ 2 / (8 * L) ≤ (L - m) / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * L)).mpr
    linarith only [mul_le_mul_of_nonneg_left (sub_le_self L (Nat.cast_nonneg m))
      (sub_nonneg.mpr hm)]
  linarith only [hm,hs,hb]

theorem trivial_suffices {m L q : ℝ} (hm : 0 ≤ m) (hL : 0 < L)
    (hle : m ≤ L) (hq : q ≤ L) :
    q ≤ 3 * L / 2 - (L - m) ^ 2 / (8 * L) := by
  have hs : (L - m) ^ 2 / (8 * L) ≤ L / 8 := by
    apply (div_le_iff₀ (by positivity : 0 < 8 * L)).mpr
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hle) (sub_le_self L hm) 2]
  linarith only [hs,hL,hq]

theorem grid_error {N D L Y : ℝ} (hN : 1 ≤ N) (hD : D = 256 * N ^ 4)
    (hle : L ≤ N - 1) (hc : D * Y ≤ (D + N) * L + N) :
    Y ≤ L + 1 / (256 * N ^ 2) := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 256 * N ^ 2)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < N ^ 2)
  rw [hD] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left hle hn.le]

end MAP.Saving
