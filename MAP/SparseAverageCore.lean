/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseCore
public import MAP.BasicPointCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete thresholds for sparse paid support

Use the sequence 1/4, 1/8, 1/16, … . The small-link charges at a fixed
label first double at each step and then vanish. The distance between
two sampled thresholds is at least their index difference times the
smallest step size.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset

def dyadic (i : ℕ) : ℝ := 1 / 2 ^ (i + 2)

theorem dyadic_pos (i : ℕ) : 0 < dyadic i := by
  unfold dyadic
  positivity

theorem dyadic_le (i : ℕ) : dyadic i ≤ 1 / 4 := by
  have he : (4 : ℝ) ≤ (2 : ℝ) ^ (i+2) := by
    calc
      _ = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  exact one_div_le_one_div_of_le (by norm_num) he

theorem dyadic_reciprocal {i n : ℕ} (hi : i ≤ n) :
    1 / dyadic i ≤ (2 : ℝ) ^ (n + 2) := by
  rw [dyadic,one_div_one_div]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem dyadic_gap {i j n : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    (j : ℝ) ≤ i + (2 : ℝ) ^ (n + 2) * (dyadic i - dyadic j) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have he : dyadic j - dyadic (j+1) = dyadic (j+1) := by
      rw [dyadic,dyadic,show j + 1 + 2 = j + 2 + 1 by omega,pow_succ]
      simp only [one_div,mul_inv]
      ring
    have hg := (div_le_iff₀ (dyadic_pos _)).mp (dyadic_reciprocal hj)
    rw [Nat.cast_succ]
    have hmul := congrArg (fun t => (2 : ℝ) ^ (n + 2) * t) he
    linarith only [ih (by omega),hg,hmul]

/-- At most one sample, plus the window width in units of the smallest
step, can lie in a closed interval. -/
theorem dyadic_window {n : ℕ} {S : Finset ℕ} {a w : ℝ} (hw : 0 ≤ w)
    (hs : S ⊆ range n) (h : ∀ i ∈ S, a ≤ dyadic i ∧ dyadic i ≤ a + w) :
    (S.card : ℝ) ≤ 1 + (2 : ℝ) ^ (n + 2) * w := by
  by_cases hn : S.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨i,hi,hmin⟩ := exists_min_image S id hn
  obtain ⟨j,hj,hmax⟩ := exists_max_image S id hn
  have hij : i ≤ j := hmin _ hj
  have hc : S ⊆ Icc i j := fun b hb => mem_Icc.mpr ⟨hmin b hb,hmax b hb⟩
  have hcard := card_le_card hc
  rw [Nat.card_Icc] at hcard
  have hbound : (S.card : ℝ) + i ≤ j + 1 := by
    exact_mod_cast (show S.card + i ≤ j + 1 by omega)
  have he : dyadic i - dyadic j ≤ w := by linarith only [(h i hi).2,(h j hj).1]
  have hmul := mul_le_mul_of_nonneg_left he (show 0 ≤ (2 : ℝ) ^ (n + 2) by positivity)
  linarith only [hbound,hmul,dyadic_gap hij (mem_range.mp (hs hj)).le]

/-- The sum before any positive term is at most that term, since
successive positive terms double. Every term is less than one. -/
private theorem dyadic_terms {r : ℝ} (hr : 0 < r) (n : ℕ) :
    let s := ∑ i ∈ range n, if 0 < r ∧ r < dyadic i then r / dyadic i else 0
    s ≤ 2 ∧ s ≤ r * 2 ^ (n + 2) := by
  dsimp only
  induction n with
  | zero =>
    rw [range_zero,sum_empty]
    constructor <;> positivity
  | succ n ih =>
    rw [sum_range_succ,show n + 1 + 2 = n + 2 + 1 by omega,pow_succ]
    split
    · next h =>
      have hlt : r * 2 ^ (n + 2) < 1 := (lt_div_iff₀ (by positivity)).mp h.2
      rw [dyadic,div_eq_mul_inv r,one_div,inv_inv]
      constructor <;> linarith only [ih.2,hlt]
    · have hp : 0 ≤ r * 2 ^ (n + 2) := by positivity
      constructor <;> linarith only [ih.1,ih.2,hp]

/-- Every positive label contributes at most two across all sampled
thresholds. A label outside the positive support contributes nothing. -/
theorem sum_dyadic_weight {E : Type} [Fintype E] (x : E → ℝ) (n : ℕ) :
    ∑ i ∈ range n, weight x (dyadic i) ≤ 2 * ((BasicPoint.support x).card : ℝ) := by
  classical
  simp only [weight,small,sum_filter]
  rw [sum_comm]
  calc
    _ = ∑ e ∈ BasicPoint.support x, ∑ i ∈ range n,
        if 0 < x e ∧ x e < dyadic i then x e / dyadic i else 0 := by
      symm
      refine sum_subset (subset_univ _) ?_
      intro e _ he
      simp [mt BasicPoint.mem_support.mpr he]
    _ ≤ ∑ _e ∈ BasicPoint.support x, (2 : ℝ) :=
      sum_le_sum fun _ he => (dyadic_terms (BasicPoint.mem_support.mp he) n).1
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

end MAP.Sparse
end
