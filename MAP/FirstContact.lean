/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering an exact step from adjacent integer probes

For an inequality with integer slack a and slope d, a probe at l/T
checks the sign of T a + l d. If all rows pass this probe and row j
fails at the next probe, then its first zero gives a feasible step.
The bound T > M² separates distinct contact times with denominators
at most M.
-/

@[expose] public section
namespace MAP.Face

variable {I : Type*} {a d : I → ℤ} {M T l B : ℤ}

/-- Any row violated at the first infeasible probe yields an exact
contact time a j / (-d j), including a possible contact at zero. -/
theorem first_contact (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, |d i| ≤ M)
    (hM : 0 ≤ M) (hT : M ^ 2 < T) (hl : 0 ≤ l)
    (hok : ∀ i, 0 ≤ T * a i + l * d i) (j : I) (hbad : T * a j + (l + 1) * d j < 0) :
    0 < -d j ∧ (∀ i, 0 ≤ (-d j) * a i + a j * d i) ∧ (-d j) * a j + a j * d j = 0 := by
  have hpos : 0 < T := lt_of_le_of_lt (sq_nonneg M) hT
  have hp : 0 < -d j := by
    by_contra! h
    exact hbad.not_ge (add_nonneg (mul_nonneg hpos.le (ha j))
      (mul_nonneg (by omega) (by omega)))
  refine ⟨hp,?_,by ring⟩
  intro i
  by_cases hi : 0 ≤ d i
  · exact add_nonneg (mul_nonneg hp.le (ha i)) (mul_nonneg (ha j) hi)
  have hprod : (-d i) * (-d j) ≤ M * M :=
    mul_le_mul ((neg_le_abs _).trans (hd i)) ((neg_le_abs _).trans (hd j)) hp.le hM
  have hid : T * ((-d j) * a i + a j * d i) + (-d i) * (-d j) =
      (-d j) * (T * a i + l * d i) + d i * (T * a j + (l + 1) * d j) := by ring
  have hright := add_pos_of_nonneg_of_pos (mul_nonneg hp.le (hok i))
    (mul_pos_of_neg_of_neg (lt_of_not_ge hi) hbad)
  by_contra! hn
  have hneg : (-d j) * a i + a j * d i ≤ -1 := by omega
  have hscaled := mul_le_mul_of_nonneg_left hneg hpos.le
  linarith only [hscaled,hprod,hT,hid,hright]

/-- A bound on the search interval bounds the numerator of the
unreduced contact time. Its denominator is bounded by the slope bound. -/
theorem first_contact_bounds (hd : ∀ i, |d i| ≤ M) (hT : M ^ 2 < T) (hl : 0 ≤ l)
    (j : I) (hbad : T * a j + (l + 1) * d j < 0) (hB : 0 ≤ B) (htop : l + 1 ≤ T * B) :
    |d j| ≤ M ∧ a j ≤ B * M := by
  have hpos : 0 < T := lt_of_le_of_lt (sq_nonneg M) hT
  have hbound : T * a j < T * (B * M) := calc
    T * a j < (l + 1) * (-d j) := by linarith only [hbad]
    _ ≤ (l + 1) * |d j| := mul_le_mul_of_nonneg_left (neg_le_abs _) (by omega)
    _ ≤ T * B * |d j| := mul_le_mul_of_nonneg_right htop (abs_nonneg _)
    _ ≤ T * B * M := mul_le_mul_of_nonneg_left (hd j) (mul_nonneg hpos.le hB)
    _ = T * (B * M) := mul_assoc _ _ _
  exact ⟨hd j,(lt_of_mul_lt_mul_left hbound hpos.le).le⟩

end MAP.Face
