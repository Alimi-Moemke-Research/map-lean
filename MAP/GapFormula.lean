/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Caterpillar
public import MAP.LowerGraph
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Denominators and gap arithmetic for the lower-bound family

The caterpillar recurrence preserves an odd numerator as the power of
two in the denominator increases. The last split pair of links attains
the full denominator. The triangle contributions then give the two
objective formulas and the limiting ratio of Theorem 1.2.
-/

@[expose] public section
namespace MAP.Lower

open Finset Filter Topology

/-- Multiplication by d clears the denominator of a real coordinate. -/
def Clears (d : ℕ) (x : ℝ) : Prop := ∃ n : ℤ, (d : ℝ) * x = (n : ℝ)

/-- The scaled numerator changes from n to 2^(i+1) minus n. -/
theorem p_numerator (i : ℕ) : ∃ n : ℕ, n ≤ 2 ^ i ∧ Odd n ∧
    (2 : ℝ) ^ i * p i = (n : ℝ) := by
  induction i with
  | zero => exact ⟨1,by simp,by simp,by simp⟩
  | succ i ih =>
    obtain ⟨n,hn,ho,he⟩ := ih
    have hle : n ≤ 2 ^ (i + 1) := by rw [pow_succ]; omega
    refine ⟨2 ^ (i + 1) - n,Nat.sub_le ..,?_,?_⟩
    · rw [Nat.odd_iff] at ho ⊢
      rw [pow_succ]
      omega
    · rw [Nat.cast_sub hle,Nat.cast_pow,Nat.cast_ofNat,pow_succ,p_succ,← he]
      ring

/-- For a reduced fraction, the positive denominator divides every
integer multiplier that makes the value integral. -/
private theorem clears_reduced {a b : ℕ} (hc : Nat.Coprime a b)
    {x : ℝ} (he : (b : ℝ) * x = (a : ℝ)) (d : ℕ) :
    Clears d x ↔ b ∣ d := by
  constructor
  · rintro ⟨z,hz⟩
    have hreal : (d : ℝ) * a = (b : ℝ) * z := by rw [← he,← hz]; ring
    have hint : (↑(d * a) : ℤ) = ↑b * z := by exact_mod_cast hreal
    exact hc.symm.dvd_of_dvd_mul_right (Int.natCast_dvd_natCast.mp ⟨z,hint⟩)
  · rintro ⟨m,rfl⟩
    refine ⟨↑(m * a),?_⟩
    rw [Int.cast_natCast,Nat.cast_mul,Nat.cast_mul,← he]
    ring

private theorem rat_reduced {a b : ℕ} (hb : b ≠ 0) (hc : Nat.Coprime a b)
    {x : ℝ} (he : (b : ℝ) * x = (a : ℝ)) :
    ∃ q : ℚ, (q : ℝ) = x ∧ q.den = b := by
  refine ⟨(a : ℚ) / b,?_,?_⟩
  · rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,div_eq_iff (by exact_mod_cast hb)]
    exact he.symm.trans (mul_comm ..)
  · have hd := Rat.den_div_eq_of_coprime (a := (a : ℤ)) (b := (b : ℤ))
      (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hb)) (by simpa only [Int.natAbs_natCast] using hc)
    simpa only [Int.cast_natCast] using (Int.natCast_inj.mp hd)

/-- The last link f_k has exact denominator 2^k. -/
theorem clears_p_iff (i d : ℕ) : Clears d (p i) ↔ 2 ^ i ∣ d := by
  obtain ⟨n,_,ho,he⟩ := p_numerator i
  exact clears_reduced (ho.coprime_two_right.pow_right i) (by simpa using he) d

private theorem split_numerator (i : ℕ) :
    ∃ n : ℕ, Nat.Coprime n (2 ^ (i + 1)) ∧
      (↑(2 ^ (i + 1) : ℕ) : ℝ) * (p i / 2) = n := by
  obtain ⟨n,_,ho,he⟩ := p_numerator i
  refine ⟨n,ho.coprime_two_right.pow_right _,?_⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ,← he]
  ring

/-- Both links at each index below k have denominator 2^(i+1). -/
theorem clears_half_p_iff (i d : ℕ) : Clears d (p i / 2) ↔ 2 ^ (i + 1) ∣ d := by
  obtain ⟨_,hc,he⟩ := split_numerator i
  exact clears_reduced hc he d

/-- Reduced denominator of the penultimate link, expressed with Lean's
normalized rational-number representation. -/
theorem penultimate_denominator {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℚ, (q : ℝ) = p (k - 1) / 2 ∧ q.den = 2 ^ k := by
  obtain ⟨n,hc,he⟩ := split_numerator (k - 1)
  rw [Nat.sub_add_cancel hk] at hc he
  exact rat_reduced (by simp) hc he

/-- The triangle coordinates have denominator two. -/
theorem clears_half_iff (d : ℕ) : Clears d (1 / 2) ↔ 2 ∣ d := by
  simpa only [p_zero,zero_add,pow_one] using clears_half_p_iff 0 d

/-- All the permitted values are integer multiples of 2^(-k). -/
theorem clears_coordinate {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x = 1 / 2 ∨ x = p k ∨ ∃ i < k, x = p i / 2) :
    Clears (2 ^ k) x := by
  rcases hx with rfl | rfl | ⟨i,hi,rfl⟩
  · rw [clears_half_iff]
    simpa only [pow_one] using pow_dvd_pow (2 : ℕ) hk
  · exact (clears_p_iff _ _).mpr dvd_rfl
  · exact (clears_half_p_iff _ _).mpr (pow_dvd_pow _ hi)

/-- Positive common denominators of the coordinates of a labelled vector. -/
def CommonDenominator {E : Type*} (x : E → ℝ) (d : ℕ) : Prop :=
  0 < d ∧ ∀ e, Clears d (x e)

/-- Only the list of possible values and the presence of the penultimate
link are needed to certify the least common denominator. -/
theorem least_common_denominator {k : ℕ} (hk : 1 ≤ k) {E : Type*} {x : E → ℝ}
    (hx : ∀ e, x e = 1 / 2 ∨ x e = p k ∨ ∃ i < k, x e = p i / 2)
    (hlast : ∃ e, x e = p (k - 1) / 2) :
    IsLeast {d : ℕ | CommonDenominator x d} (2 ^ k) := by
  refine ⟨⟨by positivity,fun e => clears_coordinate hk (hx e)⟩,?_⟩
  intro d hd
  obtain ⟨e,he⟩ := hlast
  have hc := hd.2 e
  rw [he,clears_half_p_iff,Nat.sub_add_cancel hk] at hc
  exact Nat.le_of_dvd hd.1 hc

/-- Integral objective of the family. -/
def integralCost (k : ℕ) : ℕ := 7 * k - 3

/-- Fractional objective of the family. -/
noncomputable def fractionalCost (k : ℕ) : ℝ :=
  31 * (k : ℝ) / 6 - 19 / 9 + (-1 / 2) ^ k / 9

/-- Adding the integral price of the triangles. -/
theorem integral_formula {k : ℕ} (hk : 1 ≤ k) :
    k + 1 + 2 * (3 * k - 2) = integralCost k := by
  unfold integralCost
  omega

/-- Adding the fractional price of the triangles. -/
theorem fractional_formula {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ range (k + 1), p i) + 3 / 2 * ((3 * k - 2 : ℕ) : ℝ) = fractionalCost k := by
  rw [sum_p,Nat.cast_sub (show 2 ≤ 3 * k by omega),Nat.cast_mul]
  norm_num [fractionalCost]
  ring

theorem fractionalCost_pos {k : ℕ} (hk : 1 ≤ k) : 0 < fractionalCost k := by
  rw [← fractional_formula hk]
  have hpos : 0 < ∑ i ∈ range (k + 1), p i := by
    exact sum_pos (fun i _ => p_pos i) ⟨0,mem_range.mpr (by omega)⟩
  exact add_pos_of_pos_of_nonneg hpos (by positivity)

/-- Integrality ratio at parameter k. -/
noncomputable def ratio (k : ℕ) : ℝ := integralCost k / fractionalCost k

private theorem integral_per_index :
    Tendsto (fun k : ℕ => (integralCost k : ℝ) / k) atTop (𝓝 7) := by
  have hi : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h := (tendsto_const_nhds (x := (7 : ℝ))).sub (hi.const_mul 3)
  rw [mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hn : (k : ℝ) ≠ 0 := by positivity
  change 7 - 3 * (1 / (k : ℝ)) = _
  rw [integralCost,Nat.cast_sub (show 3 ≤ 7 * k by omega),Nat.cast_mul,sub_div,
    mul_div_assoc,div_self hn,mul_one,mul_one_div]
  norm_num

private theorem fractional_per_index :
    Tendsto (fun k : ℕ => fractionalCost k / k) atTop (𝓝 (31 / 6)) := by
  have hi : Tendsto (fun k : ℕ => (1 : ℝ) / k) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := -1 / 2) (by norm_num)
  have he := ((tendsto_const_nhds (x := (31 / 6 : ℝ))).sub
    (hi.const_mul (19 / 9))).add ((hp.div_const 9).mul hi)
  simp only [zero_div,mul_zero,sub_zero,add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hn : (k : ℝ) ≠ 0 := by positivity
  change 31 / 6 - 19 / 9 * (1 / (k : ℝ)) + ((-1 / 2) ^ k / 9) * (1 / k) = _
  have hlead : (31 : ℝ) * k / 6 / k = 31 / 6 := by
    rw [div_right_comm,mul_div_assoc,div_self hn,mul_one]
  rw [fractionalCost,add_div,sub_div,hlead,mul_one_div,mul_one_div]

/-- Divide both objectives by k and take the ratio of their limits. -/
theorem ratio_limit : Tendsto ratio atTop (𝓝 (42 / 31)) := by
  have h := integral_per_index.div fractional_per_index (by norm_num)
  rw [show (7 : ℝ) / (31 / 6) = 42 / 31 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  exact div_div_div_cancel_right₀ (show (k : ℝ) ≠ 0 by positivity) _ _

/-- Every smaller proposed upper bound fails for arbitrarily large k. -/
theorem ratio_above {c : ℝ} (hc : c < 42 / 31) (n : ℕ) :
    ∃ k ≥ n, c < ratio k :=
  ((eventually_ge_atTop n).and (ratio_limit.eventually_const_lt hc)).exists

theorem gap_lower_bound {c : ℝ} (hu : ∀ k ≥ 2, ratio k ≤ c) : 42 / 31 ≤ c := by
  by_contra! h
  obtain ⟨k,hk,hc⟩ := ratio_above h 2
  exact (hu k hk).not_gt hc

/-- The first member of the family attains 4/3. -/
theorem regression_two :
    (10 * 2 - 4 : ℕ) = 16 ∧ integralCost 2 = 11 ∧ fractionalCost 2 = 33 / 4 ∧
      ratio 2 = 4 / 3 := by
  norm_num [ratio,integralCost,fractionalCost]

/-- The second member already exceeds 4/3. -/
theorem regression_three :
    (10 * 3 - 4 : ℕ) = 26 ∧ integralCost 3 = 18 ∧ fractionalCost 3 = 107 / 8 ∧
      ratio 3 = 144 / 107 ∧ 4 / 3 < ratio 3 := by
  norm_num [ratio,integralCost,fractionalCost]

/-! ## Application to the labels of the constructed family -/

theorem integral_formula_real {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) + 1 + 2 * ((3 * k - 2 : ℕ) : ℝ) = (integralCost k : ℝ) := by
  rw [← integral_formula hk,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]

theorem fractional_formula_links {k : ℕ} (hk : 1 ≤ k) :
    caterpillarCost k (optimalF k) (optimalG k) + 3 / 2 * ((3 * k - 2 : ℕ) : ℝ) =
      fractionalCost k := by
  rw [optimal_cost,fractional_formula hk]

/-- On the constructed graph the common denominator is witnessed by
the f-link at index k-1. The proof uses the coordinate formulas alone. -/
theorem least_common_denominator_paid {k : ℕ} (hk : 1 ≤ k) {x : Paid k → ℝ}
    (hf : ∀ i : Fin (k+1), x (f i) = optimalF k i.val)
    (hg : ∀ i : Fin k, x (g i) = optimalG k i.val)
    (ht : ∀ T c, x (tri T c) = 1 / 2) :
    IsLeast {d : ℕ | CommonDenominator x d} (2 ^ k) := by
  apply least_common_denominator hk
  · rintro ((i|i)|⟨T,c⟩)
    · have he := hf i
      rw [optimalF] at he
      split at he
      next hi => exact .inr (.inr ⟨i.val,hi,he⟩)
      next hi =>
        rw [show i.val = k by omega] at he
        exact .inr (.inl he)
    · exact .inr (.inr ⟨i.val,i.isLt,(hg i).trans (ite_eq_left i.isLt)⟩)
    · exact .inl (ht T c)
  · let i : Fin (k+1) := ⟨k-1,by omega⟩
    have hi : i.val < k := by dsimp [i]; omega
    exact ⟨f i,(hf i).trans (ite_eq_left hi)⟩

end MAP.Lower
