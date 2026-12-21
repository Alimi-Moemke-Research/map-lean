/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleSavings
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Packing alternating cycles on two to eight pairs

Use costs 32/9 on the mandatory matching and 34/9 - z e on the external
paid labels. As in MAP.CycleSavings, the graph-theoretic join comparison and
the ear bound are inputs. Here we verify the finite estimates giving the
packing restriction with leading coefficient 1/15.
-/

@[expose] public section
namespace MAP.EightPairs

open Finset
open CycleSavings (variance variance_nonneg variance_lower buyCharge)

variable {E C : Type}

/-- Three labels of value 2/3 attain equality. For four or more labels
the term 1 - t/9 alone is at most 5/9. -/
theorem short_cycle_loss (z : E → ℝ) (A : Finset E) (lo : 2 ≤ A.card) :
    min 1 ((∑ e ∈ A, z e) / 2) - (A.card : ℝ) / 9 ≤ 5 / 9 + variance z A / 3 := by
  by_cases hi : 4 ≤ A.card
  · have h : (4 : ℝ) ≤ A.card := by exact_mod_cast hi
    linarith only [h,variance_nonneg z A,min_le_left (1 : ℝ) ((∑ e ∈ A, z e) / 2)]
  have hvar := variance_lower z A
  let p := ∑ e ∈ A, z e
  have hsq := sq_nonneg (p - 2)
  change min 1 (p / 2) - (A.card : ℝ) / 9 ≤ _
  change (p - (A.card : ℝ) / 3) ^ 2 ≤ _ at hvar
  have hc : A.card = 2 ∨ A.card = 3 := by omega
  rcases hc with h | h <;> rw [h] at hvar ⊢ <;>
    norm_num only [Nat.cast_ofNat] at hvar ⊢ <;>
    rcases le_total 1 (p / 2) with hp | hp
  all_goals
    first | rw [min_eq_left hp] | rw [min_eq_right hp]
    linarith only [hsq,hvar,hp]

/-- Half the increase in join cost compared with the mandatory matching. -/
noncomputable def joinCharge (a d : ℕ) (p : ℝ) : ℝ :=
  (16 : ℝ) / 9 * d + ((a : ℝ) + d) / 9 - p / 2

theorem component_bound (z : E → ℝ) (A : Finset E) (a d : ℕ)
    (hcard : A.card = a + d) (ha : 1 ≤ a) (hcycle : d = 0 → 2 ≤ a) :
    buyCharge d (∑ e ∈ A, z e) ≤ joinCharge a d (∑ e ∈ A, z e) +
      (if d = 0 ∧ a ≤ 8 then 5 / 9 else 0) + variance z A / 3 := by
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
    by_cases h : a ≤ 8
    · have hc := short_cycle_loss z A (hcard.symm ▸ hcycle rfl)
      rw [hcard] at hc
      rw [ite_eq_left ⟨rfl,h⟩,Nat.cast_zero]
      linarith only [hc]
    · have h9 : (9 : ℝ) ≤ a := by exact_mod_cast Nat.lt_iff_add_one_le.mp (lt_of_not_ge h)
      rw [ite_eq_right (fun he => h he.2),Nat.cast_zero]
      linarith only [h9,hv,min_le_left (1 : ℝ) ((∑ e ∈ A, z e) / 2)]
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    simp only [buyCharge,joinCharge,hd,false_and,ite_false]
    linarith only [hv,hd1,ha1]

theorem rank_saving (z : E → ℝ) (A : Finset E) (m : ℕ)
    (hrank : A.card + 3 ≤ 3 * m) (hmass : (m : ℝ) ≤ ∑ e ∈ A, z e) :
    2 * (∑ e ∈ A, z e) / 27 - (∑ e ∈ A, z e ^ 2) / 3 + variance z A / 3 ≤
      -((m : ℝ) + 3) / 27 := by
  linarith only [CycleSavings.rank_saving z A m hrank hmass,hmass]

def short (S : Finset C) (a d : C → ℕ) : Finset C :=
  S.filter (fun i => d i = 0 ∧ a i ≤ 8)

theorem sum_component_bound (z : E → ℝ) (A : Finset E) (S : Finset C)
    (J : C → Finset E) (a d : C → ℕ)
    (hsub : ∀ i ∈ S, J i ⊆ A) (hdis : (↑S : Set C).PairwiseDisjoint J)
    (hcard : ∀ i ∈ S, (J i).card = a i + d i) (ha : ∀ i ∈ S, 1 ≤ a i)
    (hcycle : ∀ i ∈ S, d i = 0 → 2 ≤ a i) :
    (∑ i ∈ S, buyCharge (d i) (∑ e ∈ J i, z e)) ≤
      (∑ i ∈ S, joinCharge (a i) (d i) (∑ e ∈ J i, z e)) +
      ((short S a d).card : ℝ) * (5 / 9) + variance z A / 3 := by
  classical
  have hlocal := sum_le_sum (s := S) fun i hi =>
    component_bound z (J i) (a i) (d i) (hcard i hi) (ha i hi) (hcycle i hi)
  have hcount :
      (∑ i ∈ S, if d i = 0 ∧ a i ≤ 8 then (5 / 9 : ℝ) else 0) =
      ((short S a d).card : ℝ) * (5 / 9) := by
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

/-- A bound for the purchase from the component data with the new join costs. -/
theorem short_bound (z : E → ℝ) (A : Finset E) (S : Finset C)
    (J : C → Finset E) (a d : C → ℕ) (m H : ℕ) (U L I : ℝ)
    (hsub : ∀ i ∈ S, J i ⊆ A) (hdis : (↑S : Set C).PairwiseDisjoint J)
    (hcard : ∀ i ∈ S, (J i).card = a i + d i) (ha : ∀ i ∈ S, 1 ≤ a i)
    (hcycle : ∀ i ∈ S, d i = 0 → 2 ≤ a i)
    (hrank : A.card + 3 ≤ 3 * m) (hmass : (m : ℝ) ≤ ∑ e ∈ A, z e)
    (hjoin : (∑ i ∈ S, joinCharge (a i) (d i) (∑ e ∈ J i, z e)) ≤
      32 / 27 * (U - m) + 2 * (∑ e ∈ A, z e) / 27 - (∑ e ∈ A, z e ^ 2) / 3)
    (hear : I ≤ 3 / 2 * U + ∑ i ∈ S, buyCharge (d i) (∑ e ∈ J i, z e))
    (hU : U ≤ L) (hH : (short S a d).card ≤ H) :
    I ≤ 3 / 2 * L - ((m : ℝ) + 3) / 27 + 32 / 27 * (L - m) + 5 / 9 * H := by
  have hc := sum_component_bound z A S J a d hsub hdis hcard ha hcycle
  have hr := rank_saving z A m hrank hmass
  have hcount : ((short S a d).card : ℝ) ≤ H := by exact_mod_cast hH
  linarith only [hc,hr,hjoin,hear,hU,hcount]

/-- In particular, if both deficits are sublinear, the number of short
cycles is at least (1/15 - o(1)) times the comparison value. -/
theorem packing_lower {m H : ℕ} {L I : ℝ}
    (h : I ≤ 3 / 2 * L - ((m : ℝ) + 3) / 27 + 32 / 27 * (L - m) + 5 / 9 * H) :
    (L + 3 - 27 * (3 / 2 * L - I) - 33 * (L - m)) / 15 ≤ H := by
  linarith only [h]

/-- The factor on an optimal support free of alternating cycles on two
to eight pairs, using the strengthened quadratic excess bound. -/
theorem no_short_optimal {m : ℕ} {L I : ℝ} (hm : 2 ≤ m) (hL : 0 < L)
    (hshort : I ≤ 3 / 2 * L - ((m : ℝ) + 3) / 27 + 32 / 27 * (L - m))
    (hexcess : I ≤ 3 / 2 * L - (L - m) ^ 2 / (6 * (m : ℝ) - 6)) :
    I ≤ (3 / 2 - 1 / 6732) * L := by
  rcases le_total (L - m) (L / 34) with h | h
  · linarith only [hshort,h,hL]
  · have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hsq := pow_le_pow_left₀ (by linarith only [hL] : 0 ≤ L / 34) h 2
    have hmul := mul_le_mul_of_nonneg_left
      (show (m : ℝ) ≤ 33 * L / 34 by linarith only [h]) hL.le
    have hsaving : L / 6732 ≤ (L - m) ^ 2 / (6 * (m : ℝ) - 6) := by
      rw [le_div_iff₀ (by linarith only [hm'])]
      linarith only [hsq,hmul,hL]
    linarith only [hsaving,hexcess]

end MAP.EightPairs
