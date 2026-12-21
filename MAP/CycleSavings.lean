/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cost of the short alternating cycles in the join argument

The hypotheses below use the paid labels of disjoint join components.
The join cost comparison and the ear construction bound are inputs.
All estimates from these two inequalities to the final savings bound
are arithmetic on finite families.
-/

@[expose] public section
namespace MAP.CycleSavings

open Finset

variable {E C : Type}

/-- The contribution of a subset of paid labels to the sum of squared deviations. -/
noncomputable def variance (z : E → ℝ) (A : Finset E) : ℝ :=
  ∑ e ∈ A, (z e - 1 / 3) ^ 2

theorem variance_nonneg (z : E → ℝ) (A : Finset E) : 0 ≤ variance z A :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem variance_lower (z : E → ℝ) (A : Finset E) :
    ((∑ e ∈ A, z e) - (A.card : ℝ) / 3) ^ 2 ≤ A.card * variance z A := by
  have hc := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun e => z e - 1 / 3)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sum_sub_distrib] at hc
  rw [show (A.card : ℝ) / 3 = A.card * (1 / 3 : ℝ) by ring]
  exact hc

/-- At fixed length the largest loss occurs at mass two. At length three,
the three paid values 2/3 attain equality. -/
theorem short_cycle_loss (z : E → ℝ) (A : Finset E) (lo : 2 ≤ A.card) (hi : A.card ≤ 6) :
    min 1 ((∑ e ∈ A, z e) / 2) - (A.card : ℝ) / 7 ≤ 29 / 63 + variance z A / 3 := by
  have hvar := variance_lower z A
  let p := ∑ e ∈ A, z e
  have hsq := sq_nonneg (p - 2)
  change min 1 (p / 2) - (A.card : ℝ) / 7 ≤ _
  change (p - (A.card : ℝ) / 3) ^ 2 ≤ _ at hvar
  have hc : A.card = 2 ∨ A.card = 3 ∨ A.card = 4 ∨ A.card = 5 ∨ A.card = 6 := by omega
  rcases hc with h | h | h | h | h <;> rw [h] at hvar ⊢ <;>
    norm_num only [Nat.cast_ofNat] at hvar ⊢ <;>
    rcases le_total 1 (p / 2) with hp | hp
  all_goals
    first | rw [min_eq_left hp] | rw [min_eq_right hp]
    linarith only [hsq,hvar,hp]

/-- Half the difference of the component's join cost and the cost of
its mandatory matching. Here a counts missing free edges and d is the
join cardinality in excess of the matching. -/
noncomputable def joinCharge (a d : ℕ) (p : ℝ) : ℝ :=
  (12 : ℝ) / 7 * d + ((a : ℝ) + d) / 7 - p / 2

/-- A component is kept if it has positive excess or mass at least two. -/
noncomputable def buyCharge (d : ℕ) (p : ℝ) : ℝ :=
  if d = 0 ∧ p < 2 then 0 else (d : ℝ) + 1 - p / 2

theorem component_bound (z : E → ℝ) (A : Finset E) (a d : ℕ)
    (hcard : A.card = a + d) (ha : 1 ≤ a) (hcycle : d = 0 → 2 ≤ a) :
    buyCharge d (∑ e ∈ A, z e) ≤ joinCharge a d (∑ e ∈ A, z e) +
      (if d = 0 ∧ a ≤ 6 then 29 / 63 else 0) + variance z A / 3 := by
  have hv := variance_nonneg z A
  by_cases hd : d = 0
  · subst d
    simp only [Nat.add_zero] at hcard
    have hbuy : buyCharge 0 (∑ e ∈ A, z e) =
        min 1 ((∑ e ∈ A, z e) / 2) - (∑ e ∈ A, z e) / 2 := by
      unfold buyCharge
      split
      · rename_i h
        rw [min_eq_right (by linarith only [h.2])]
        ring
      · rename_i h
        have he : 2 ≤ ∑ e ∈ A, z e := le_of_not_gt fun hlt => h ⟨rfl,hlt⟩
        rw [min_eq_left (by linarith only [he])]
        simp
    rw [hbuy,joinCharge]
    by_cases h : a ≤ 6
    · have hc := short_cycle_loss z A (hcard.symm ▸ hcycle rfl) (hcard.symm ▸ h)
      rw [hcard] at hc
      rw [ite_eq_left ⟨rfl,h⟩,Nat.cast_zero]
      linarith only [hc]
    · have h7 : (7 : ℝ) ≤ a := by exact_mod_cast Nat.lt_iff_add_one_le.mp (lt_of_not_ge h)
      rw [ite_eq_right (fun he => h he.2),Nat.cast_zero]
      linarith only [h7,hv,min_le_left (1 : ℝ) ((∑ e ∈ A, z e) / 2)]
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    simp only [buyCharge,joinCharge,hd,false_and,ite_false]
    linarith only [hv,hd1,ha1]

/-- Sparsity and the sum of the block cut constraints yield a global
saving as well as a budget for all the local variance terms. -/
theorem rank_saving (z : E → ℝ) (A : Finset E) (m : ℕ)
    (hrank : A.card + 3 ≤ 3 * m) (hmass : (m : ℝ) ≤ ∑ e ∈ A, z e) :
    2 * (∑ e ∈ A, z e) / 21 - (∑ e ∈ A, z e ^ 2) / 3 + variance z A / 3 ≤
      -((m : ℝ) + 7) / 63 := by
  have he : variance z A = (∑ e ∈ A, z e ^ 2) - 2 / 3 * (∑ e ∈ A, z e) +
      (A.card : ℝ) * (1 / 9) := by
    rw [variance,mul_sum,← nsmul_eq_mul,← sum_const,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have h : (A.card : ℝ) + 3 ≤ 3 * m := by exact_mod_cast hrank
  linarith only [he,h,hmass]

/-- Short cycles are the components of zero excess with at most six missing
matching edges. The lower bound of two is imposed in the component data. -/
def short (S : Finset C) (a d : C → ℕ) : Finset C :=
  S.filter (fun i => d i = 0 ∧ a i ≤ 6)

theorem sum_component_bound (z : E → ℝ) (A : Finset E) (S : Finset C)
    (J : C → Finset E) (a d : C → ℕ)
    (hsub : ∀ i ∈ S, J i ⊆ A) (hdis : (↑S : Set C).PairwiseDisjoint J)
    (hcard : ∀ i ∈ S, (J i).card = a i + d i) (ha : ∀ i ∈ S, 1 ≤ a i)
    (hcycle : ∀ i ∈ S, d i = 0 → 2 ≤ a i) :
    (∑ i ∈ S, buyCharge (d i) (∑ e ∈ J i, z e)) ≤
      (∑ i ∈ S, joinCharge (a i) (d i) (∑ e ∈ J i, z e)) +
      ((short S a d).card : ℝ) * (29 / 63) + variance z A / 3 := by
  classical
  have hlocal := sum_le_sum (s := S) fun i hi =>
    component_bound z (J i) (a i) (d i) (hcard i hi) (ha i hi) (hcycle i hi)
  have hcount :
      (∑ i ∈ S, if d i = 0 ∧ a i ≤ 6 then (29 / 63 : ℝ) else 0) =
      ((short S a d).card : ℝ) * (29 / 63) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  have hsum : (∑ i ∈ S, variance z (J i)) ≤ variance z A := by
    unfold variance
    rw [← sum_biUnion hdis]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
    intro e he
    obtain ⟨i,hi,hei⟩ := mem_biUnion.mp he
    exact hsub i hi hei
  rw [sum_add_distrib,sum_add_distrib,hcount] at hlocal
  apply hlocal.trans
  apply add_le_add_right
  simp only [div_eq_mul_inv,← sum_mul]
  exact mul_le_mul_of_nonneg_right hsum (by norm_num)

/-- Numerical part of the short-cycle theorem. A is the external positive
support of the basic solution z of total value U. The paid join labels J i
in distinct components are disjoint. The join comparison and the ear bound
are assumptions, so no graph theorem about minimum joins is required here. -/
theorem short_bound (z : E → ℝ) (A : Finset E) (S : Finset C)
    (J : C → Finset E) (a d : C → ℕ) (m H : ℕ) (U L I : ℝ)
    (hsub : ∀ i ∈ S, J i ⊆ A) (hdis : (↑S : Set C).PairwiseDisjoint J)
    (hcard : ∀ i ∈ S, (J i).card = a i + d i) (ha : ∀ i ∈ S, 1 ≤ a i)
    (hcycle : ∀ i ∈ S, d i = 0 → 2 ≤ a i)
    (hrank : A.card + 3 ≤ 3 * m) (hmass : (m : ℝ) ≤ ∑ e ∈ A, z e)
    (hjoin : (∑ i ∈ S, joinCharge (a i) (d i) (∑ e ∈ J i, z e)) ≤
      8 / 7 * (U - m) + 2 * (∑ e ∈ A, z e) / 21 - (∑ e ∈ A, z e ^ 2) / 3)
    (hear : I ≤ 3 / 2 * U + ∑ i ∈ S, buyCharge (d i) (∑ e ∈ J i, z e))
    (hU : U ≤ L) (hH : (short S a d).card ≤ H) :
    I ≤ 3 / 2 * L - ((m : ℝ) + 7) / 63 + 8 / 7 * (L - m) + 29 / 63 * H := by
  have hc := sum_component_bound z A S J a d hsub hdis hcard ha hcycle
  have hr := rank_saving z A m hrank hmass
  have hcount : ((short S a d).card : ℝ) ≤ H := by exact_mod_cast hH
  linarith only [hc,hr,hjoin,hear,hU,hcount]

/-- A finite form of the asymptotic 1/29 packing restriction. -/
theorem packing_lower {m H : ℕ} {L I : ℝ}
    (h : I ≤ 3 / 2 * L - ((m : ℝ) + 7) / 63 + 8 / 7 * (L - m) + 29 / 63 * H) :
    (L + 7 - 63 * (3 / 2 * L - I) - 73 * (L - m)) / 29 ≤ H := by
  linarith only [h]

/-- The factor on supports without short cycles, using the quadratic
excess bound expressed without division by the comparison value. -/
theorem no_short_saving {m : ℕ} {L I : ℝ} (hL : 0 < L)
    (hshort : I ≤ 3 / 2 * L - ((m : ℝ) + 7) / 63 + 8 / 7 * (L - m))
    (hexcess : (L - m) ^ 2 ≤ 8 * L * (3 / 2 * L - I)) :
    I ≤ (3 / 2 - 1 / 43808) * L := by
  rcases le_total (L - m) (L / 74) with h | h
  · linarith only [hshort,h,hL]
  · have hsq := pow_le_pow_left₀ (by linarith only [hL] : 0 ≤ L / 74) h 2
    apply le_of_mul_le_mul_left _ hL
    linarith only [hsq,hexcess]

/-- For a solution attaining the strengthened rank and two-forest bounds,
use the component count m and the number M of mandatory edges to sharpen
the denominator in the quadratic saving. Here s counts positive labels and
f counts flexibility operations. -/
theorem strong_excess {m M s f : ℕ} {L I : ℝ} (hm : 2 ≤ m)
    (hs : 0 < s) (hrank : s + 3 ≤ 2 * m + M)
    (hforest : L + 2 ≤ 2 * (m : ℝ) + M) (hf : (f : ℝ) ≤ L - m)
    (hstar : I ≤ 3 / 2 * L - (L - m - f) - (f : ℝ) ^ 2 / (2 * s)) :
    I ≤ 3 / 2 * L - (L - m) ^ 2 / (2 * (2 * (m : ℝ) - 3 + M)) := by
  let s₀ : ℝ := 2 * (m : ℝ) - 3 + M
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr : (s : ℝ) + 3 ≤ 2 * (m : ℝ) + M := by exact_mod_cast hrank
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hss : (s : ℝ) ≤ s₀ := by unfold s₀; linarith only [hr]
  have hη : L - m ≤ s₀ := by unfold s₀; linarith only [hforest,hm']
  have hpos : (0 : ℝ) < 2 * s₀ := by linarith only [hs',hss]
  have hmul := mul_nonneg (sub_nonneg.mpr hf)
    (show (0 : ℝ) ≤ 2 * s₀ - (L - m) - f by linarith only [hη,hf])
  have hsaving : (L - m) ^ 2 / (2 * s₀) ≤
      (L - m - f) + (f : ℝ) ^ 2 / (2 * s₀) := by
    rw [div_le_iff₀ hpos,add_mul,div_mul_cancel₀ _ hpos.ne']
    linarith only [hmul]
  have hden := div_le_div_of_nonneg_left (sq_nonneg (f : ℝ))
    (show (0 : ℝ) < 2 * s by linarith only [hs'])
    (show 2 * (s : ℝ) ≤ 2 * s₀ by linarith only [hss])
  change I ≤ 3 / 2 * L - (L - m) ^ 2 / (2 * s₀)
  linarith only [hden,hsaving,hstar]

/-- On an optimal support with no short alternating cycle, the denominator
6m - 6 for a perfect matching strengthens the uniform saving. -/
theorem no_short_optimal {m : ℕ} {L I : ℝ} (hm : 2 ≤ m) (hL : 0 < L)
    (hshort : I ≤ 3 / 2 * L - ((m : ℝ) + 7) / 63 + 8 / 7 * (L - m))
    (hexcess : I ≤ 3 / 2 * L - (L - m) ^ 2 / (6 * (m : ℝ) - 6)) :
    I ≤ (3 / 2 - 1 / 32412) * L := by
  rcases le_total (L - m) (L / 74) with h | h
  · linarith only [hshort,h,hL]
  · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hsq := pow_le_pow_left₀ (by linarith only [hL] : 0 ≤ L / 74) h 2
    have hmul := mul_le_mul_of_nonneg_left
      (show (m : ℝ) ≤ 73 * L / 74 by linarith only [h]) hL.le
    have hsaving : L / 32412 ≤ (L - m) ^ 2 / (6 * (m : ℝ) - 6) := by
      rw [le_div_iff₀ (by linarith only [hm'])]
      linarith only [hsq,hmul,hL]
    linarith only [hsaving,hexcess]

end MAP.CycleSavings
