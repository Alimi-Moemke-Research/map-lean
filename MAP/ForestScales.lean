/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Forest augmentation near the degree bound

Numerical part of the proof. The sets S and R consist of links avoiding
internal vertices and the exceptional subset of these links, respectively.
The graph reduction supplies a bound at each scale and the rank argument
bounds the strictly fractional columns outside R. The results here make
both assumptions explicit.
-/

@[expose] public section
namespace MAP.ForestScales

open Finset

/-- Distance to the nearest integer. -/
noncomputable def distInt (t : ℝ) : ℝ := min (Int.fract t) (1 - Int.fract t)

/-- The price of the optional copy is twice its fractional residue, capped at one. -/
theorem reservation_identity (t : ℝ) :
    (⌊t⌋ : ℝ) + min (1 : ℝ) (2 * Int.fract t) = t + distInt t := by
  have ht := Int.self_sub_fract t
  unfold distInt
  rcases le_total (2 * Int.fract t) 1 with h | h
  · rw [min_eq_right h, min_eq_left (by linarith only [h] : Int.fract t ≤ 1 - Int.fract t)]
    linarith only [ht]
  · rw [min_eq_left h, min_eq_right (by linarith only [h] : 1 - Int.fract t ≤ Int.fract t)]
    linarith only [ht]

theorem distInt_le {t : ℝ} (ht : 0 ≤ t) : distInt t ≤ t := by
  have h : (0 : ℝ) ≤ ⌊t⌋ := by exact_mod_cast Int.floor_nonneg.mpr ht
  exact (min_le_left _ _).trans (by linarith only [h,Int.self_sub_fract t])

theorem distInt_double (t : ℝ) : distInt t + distInt (2 * t) / 2 ≤ 1 / 2 := by
  have he : Int.fract (2 * t) = Int.fract (2 * Int.fract t) := by
    conv_lhs =>
      rw [show 2 * t = 2 * Int.fract t + (↑(2 * ⌊t⌋) : ℝ) by
        push_cast
        linarith only [Int.self_sub_fract t]]
    exact Int.fract_add_intCast _ _
  unfold distInt
  rw [he]
  by_cases h : 2 * Int.fract t < 1
  · rw [Int.fract_eq_self.mpr ⟨by linarith only [Int.fract_nonneg t],h⟩]
    linarith only [min_le_left (Int.fract t) (1 - Int.fract t),
      min_le_right (2 * Int.fract t) (1 - 2 * Int.fract t)]
  · have hh : Int.fract (2 * Int.fract t) = 2 * Int.fract t - 1 := by
      rw [← Int.fract_sub_one]
      exact Int.fract_eq_self.mpr ⟨by linarith only [h],by linarith only [Int.fract_lt_one t]⟩
    rw [hh]
    linarith only [min_le_right (Int.fract t) (1 - Int.fract t),
      min_le_left (2 * Int.fract t - 1) (1 - (2 * Int.fract t - 1))]

/-- Additive error in the price for a link outside B. -/
noncomputable def charge (r : ℕ) (x : ℝ) : ℝ :=
  (3 / (2 * r)) * distInt (r * x)

theorem charge_le {r : ℕ} (hr : 1 ≤ r) {x : ℝ} (hx : 0 ≤ x) :
    charge r x ≤ 3 / 2 * x := by
  have hr' : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one (Nat.one_le_cast.mpr hr)
  calc
    _ ≤ 3 / (2 * (r : ℝ)) * (r * x) :=
      mul_le_mul_of_nonneg_left (distInt_le (mul_nonneg hr'.le hx)) (by positivity)
    _ = _ := by field_simp

theorem charge_pair {r : ℕ} (hr : 1 ≤ r) (x : ℝ) :
    charge r x + charge (2 * r) x ≤ 3 / (4 * (r : ℝ)) := by
  have hr' : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one (Nat.one_le_cast.mpr hr)
  unfold charge
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc (2 : ℝ) (r : ℝ) x]
  field_simp
  have h := distInt_double (r * x)
  rw [← mul_assoc (2 : ℝ) (r : ℝ) x] at h
  linarith only [h]

theorem charge_integral (r : ℕ) {x : ℝ} (hx : x = 0 ∨ x = 1) :
    charge r x = 0 := by
  rcases hx with rfl | rfl <;> simp [charge,distInt]

variable {E : Type} [DecidableEq E]

/-- Strictly fractional labels left after setting aside R. -/
noncomputable def columns (x : E → ℝ) (S R : Finset E) : Finset E :=
  (S \ R).filter fun e => 0 < x e ∧ x e < 1

/-- Twice the mean excess price at scales r and 2r. -/
theorem sum_charge_pair {r : ℕ} (hr : 1 ≤ r) (x : E → ℝ) {S R : Finset E}
    (hR : R ⊆ S) (hx : ∀ e ∈ S, 0 ≤ x e ∧ x e ≤ 1) :
    (∑ e ∈ S, charge r (x e)) + (∑ e ∈ S, charge (2 * r) (x e)) ≤
      ((columns x S R).card : ℝ) * (3 / (4 * r)) + 3 * ∑ e ∈ R, x e := by
  let f := fun e => charge r (x e) + charge (2 * r) (x e)
  have hc : ∑ e ∈ columns x S R, f e = ∑ e ∈ S \ R, f e := by
    refine sum_subset (filter_subset _ _) ?_
    intro e he hm
    obtain ⟨hl,hu⟩ := hx e (mem_sdiff.mp he).1
    have h : x e = 0 ∨ x e = 1 := by
      by_cases h0 : x e = 0
      · exact Or.inl h0
      by_cases h1 : x e = 1
      · exact Or.inr h1
      exact False.elim (hm (mem_filter.mpr ⟨he,hl.lt_of_ne (Ne.symm h0),hu.lt_of_ne h1⟩))
    simp [f,charge_integral _ h]
  rw [← sum_add_distrib,← sum_sdiff (f := f) hR,← hc]
  refine add_le_add ?_ ?_
  · simpa only [nsmul_eq_mul] using
      sum_le_card_nsmul (columns x S R) f (3 / (4 * (r : ℝ)))
        (fun e _ => charge_pair hr (x e))
  · rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    have hne := (hx e (hR he)).1
    unfold f
    linarith only [charge_le hr hne,charge_le (by omega : 1 ≤ 2 * r) hne]

/-- Bound obtained by the graph reduction at one scale. D is the branching
excess, b is the mass meeting internal vertices and z counts that mass
per internal endpoint. The sum ranges over the remaining paid labels. -/
noncomputable def estimate (x : E → ℝ) (S : Finset E) (L D b z : ℝ) (r : ℕ) : ℝ :=
  2 * D + 3 / 2 * (L - b) + 3 * b + 2 * r * z + ∑ e ∈ S, charge r (x e)

theorem mean_estimate {r : ℕ} (hr : 1 ≤ r) {x : E → ℝ} {S R : Finset E}
    {L D b z k ξ : ℝ} (hR : R ⊆ S) (hx : ∀ e ∈ S, 0 ≤ x e ∧ x e ≤ 1)
    (hsmall : ∑ e ∈ R, x e ≤ z / 2) (hrank : ((columns x S R).card : ℝ) ≤ 3 * k + 2 * D)
    (hD : 0 ≤ D) (hb : b ≤ z) (hbudget : D + z ≤ 2 * ξ) :
    (estimate x S L D b z r + estimate x S L D b z (2 * r)) / 2 ≤
      3 / 2 * L + (6 * r + 9 / 2) * ξ + 9 * k / (8 * r) := by
  have hr' : 1 ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one hr'
  have hs := sum_charge_pair hr x hR hx
  have hp := mul_le_mul_of_nonneg_right hrank (by positivity : 0 ≤ 3 / (4 * (r : ℝ)))
  have hb' := mul_le_mul_of_nonneg_left hbudget (by positivity : 0 ≤ 3 * (r : ℝ) + 9 / 4)
  have hD' : D * (3 / (4 * (r : ℝ))) ≤ (3 * r + 1 / 4) * D := by
    rw [mul_comm D]
    apply mul_le_mul_of_nonneg_right _ hD
    rw [div_le_iff₀ (by positivity : 0 < 4 * (r : ℝ))]
    nlinarith only [hr']
  unfold estimate
  rw [Nat.cast_mul,Nat.cast_ofNat]
  rw [show 9 * k / (8 * (r : ℝ)) = 3 / 2 * k * (3 / (4 * r)) by field_simp; ring]
  linarith only [hs,hp,hsmall,hD',hb,hb']

/-- An integer scale within the required quadratic brackets. The upper bound
also controls the scale when the excess is at least one half. -/
theorem exists_scale {a : ℝ} (ha : 0 ≤ a) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ a + 1 ∧
      (r : ℝ) * (r - 1) ≤ a ∧ a ≤ (r : ℝ) * (r + 1) := by
  have hex : ∃ n : ℕ, a ≤ ((n : ℝ) + 1) * (n + 2) := by
    obtain ⟨n,hn⟩ := exists_nat_gt a
    exact ⟨n,by nlinarith only [hn,ha]⟩
  let n := Nat.find hex
  have hu : a ≤ ((n : ℝ) + 1) * (n + 2) := Nat.find_spec hex
  have hl : ((n : ℝ) + 1) * n ≤ a := by
    cases he : n with
    | zero => simpa
    | succ m =>
      have hm : m < Nat.find hex := by change m < n; omega
      have h := lt_of_not_ge (Nat.find_min hex hm)
      push_cast
      linarith only [h]
  refine ⟨n + 1,by omega,?_⟩
  push_cast
  exact ⟨by nlinarith only [hl,sq_nonneg (n : ℝ)], by linarith only [hl], by linarith only [hu]⟩

/-- Rounding the ideal real scale to an integer. -/
theorem bracket_bound {r a : ℝ} (hr : 0 < r)
    (hl : r * (r - 1) ≤ a) (hu : a ≤ r * (r + 1)) :
    (r + a / r) ^ 2 ≤ 4 * a + 1 := by
  have hlo : r - 1 ≤ a / r := (le_div_iff₀ hr).mpr (by linarith only [hl])
  have hup : a / r ≤ r + 1 := (div_le_iff₀ hr).mpr (by linarith only [hu])
  have he : (r - a / r) ^ 2 ≤ 1 :=
    (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr
      ⟨by linarith only [hup],by linarith only [hlo]⟩)
  have heq : r * (a / r) = a := by field_simp
  linarith only [he,heq]

theorem optimized_term {r L k ξ : ℝ} (hr : 0 < r) (hξ : 0 < ξ) (hk : k = L - ξ)
    (hl : r * (r - 1) ≤ 3 * k / (16 * ξ)) (hu : 3 * k / (16 * ξ) ≤ r * (r + 1)) :
    6 * r * ξ + 9 * k / (8 * r) ≤ 3 * √((3 * L + ξ) * ξ) := by
  let a := 3 * k / (16 * ξ)
  have hs : (2 * ξ * (r + a / r)) ^ 2 ≤ (3 * L + ξ) * ξ := by
    rw [mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (bracket_bound hr hl hu)
      (sq_nonneg (2 * ξ))) ?_
    unfold a
    rw [hk]
    apply le_of_eq
    field_simp
    ring
  have hp : 6 * r * ξ + 9 * k / (8 * r) = 3 * (2 * ξ * (r + a / r)) := by
    unfold a
    field_simp
    ring
  rw [hp]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hs) (by norm_num)

/-- Conditional cost theorem for the two-scale procedure. The graph rounding
must supply the single-scale bounds at the two indicated values of r. -/
theorem forest_bound {x : E → ℝ} {S R : Finset E} {L D b z k ξ : ℝ}
    (hR : R ⊆ S) (hx : ∀ e ∈ S, 0 ≤ x e ∧ x e ≤ 1)
    (hsmall : ∑ e ∈ R, x e ≤ z / 2) (hrank : ((columns x S R).card : ℝ) ≤ 3 * k + 2 * D)
    (hD : 0 ≤ D) (hb : b ≤ z) (hbudget : D + z ≤ 2 * ξ)
    (hk : k = L - ξ) (hk0 : 0 ≤ k) (hξ : 0 < ξ) :
    ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ 3 * k / (16 * ξ) + 1 ∧
      ∀ C₁ C₂ : ℝ, C₁ ≤ estimate x S L D b z r → C₂ ≤ estimate x S L D b z (2 * r) →
        min C₁ C₂ ≤ 3 / 2 * L + 3 * √((3 * L + ξ) * ξ) + 9 / 2 * ξ := by
  obtain ⟨r,hr,hmax,hl,hu⟩ := exists_scale (by positivity : 0 ≤ 3 * k / (16 * ξ))
  refine ⟨r,hr,hmax,?_⟩
  intro C₁ C₂ h₁ h₂
  have hr0 : 0 < (r : ℝ) := lt_of_lt_of_le zero_lt_one (Nat.one_le_cast.mpr hr)
  have he := mean_estimate (L := L) hr hR hx hsmall hrank hD hb hbudget
  have ho := optimized_term hr0 hξ hk hl hu
  linarith only [min_le_left C₁ C₂,min_le_right C₁ C₂,h₁,h₂,he,ho]

end MAP.ForestScales
