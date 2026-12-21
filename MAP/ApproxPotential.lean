/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Progress of the additive approximation algorithm

Compare the integer iterates with a feasible vector scaled by D + N.
If a cut fails at scale D, its integral free contribution is at most
one, so the extra N units of scale pay for increasing every crossing
coordinate. If the total cost is too high, decreasing the coordinates
and truncating at zero also reduces squared distance.
-/

@[expose] public section
noncomputable section
namespace MAP.Approx

open Finset

variable {E : Type} [Fintype E] (x y : E → ℝ)

def energy : ℝ := ∑ e, (y e - x e) ^ 2

theorem energy_nonneg : 0 ≤ energy x y :=
  sum_nonneg fun _ _ => sq_nonneg _

variable (N D : ℕ)

private theorem add_cut [DecidableEq E] (T : Finset E) :
    energy x (fun e => y e + if e ∈ T then 1 else 0) - energy x y =
      2 * ((∑ e ∈ T, y e) - ∑ e ∈ T, x e) + T.card := by
  rw [energy,energy,← sum_sub_distrib]
  calc
    _ = ∑ e, if e ∈ T then 2 * (y e - x e) + 1 else 0 := by
      apply sum_congr rfl
      intro e _
      split <;> ring
    _ = _ := by
      rw [sum_ite_mem,univ_inter,sum_add_distrib,← mul_sum,sum_sub_distrib,
        sum_const,nsmul_eq_mul,mul_one]

/-- A deficient cut yields a unit decrease in squared distance. -/
theorem cut_progress [DecidableEq E] (T : Finset E) (f : ℕ)
    (hN : Fintype.card E < N) (hD : 0 < D) (hy : ∀ e, 0 ≤ y e)
    (hxT : (2 : ℝ) ≤ f + ∑ e ∈ T, x e)
    (hyT : (f : ℝ) + (∑ e ∈ T, y e) / D < 2) :
    energy (fun e => ((D : ℝ) + N) * x e) (fun e => y e + if e ∈ T then 1 else 0) + 1 ≤
      energy (fun e => ((D : ℝ) + N) * x e) y := by
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have ht : (T.card : ℝ) + 1 ≤ N := by
    exact_mod_cast Nat.succ_le_of_lt (T.card_le_univ.trans_lt hN)
  have hy0 := div_nonneg (sum_nonneg (s := T) (fun e _ => hy e)) hd.le
  have hf : f < 2 := by
    have : (f : ℝ) < 2 := by linarith
    exact_mod_cast this
  have hf' : (f : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hf
  have hx1 : (1 : ℝ) ≤ ∑ e ∈ T, x e := by linarith
  have hy' := (div_lt_iff₀ hd).mp (show (∑ e ∈ T, y e) / D < 2 - f by linarith)
  have hstep := add_cut (fun e => ((D : ℝ) + N) * x e) y T
  rw [← mul_sum] at hstep
  linarith only [hstep,ht,hn,hy',mul_le_mul_of_nonneg_left hxT hd.le,
    mul_le_mul_of_nonneg_left hx1 hn]

private theorem lower_coord (a b : ℝ) (ha : 0 ≤ a) :
    (max (b - 1) 0 - a) ^ 2 - (b - a) ^ 2 ≤ 2 * (a - b) + 1 := by
  rcases le_total 0 (b - 1) with hb | hb
  · rw [max_eq_left hb]
    exact le_of_eq (by ring)
  · rw [max_eq_right hb]
    linarith only [sq_nonneg (b - 1),mul_nonpos_of_nonneg_of_nonpos ha hb]

/-- A cost excess of more than N pays for lowering every coordinate. -/
theorem cost_progress (hN : Fintype.card E < N) (hx : ∀ e, 0 ≤ x e)
    (hcost : ((D : ℝ) + N) * (∑ e, x e) + N < ∑ e, y e) :
    energy (fun e => ((D : ℝ) + N) * x e) (fun e => max (y e - 1) 0) + 1 ≤
      energy (fun e => ((D : ℝ) + N) * x e) y := by
  have hc : (Fintype.card E : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hN
  have he := sum_le_sum (s := (univ : Finset E)) fun e _ =>
    lower_coord (((D : ℝ) + N) * x e) (y e) (mul_nonneg (by positivity) (hx e))
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,← mul_sum,
    sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  unfold energy
  linarith only [hc,he,hcost,Nat.cast_nonneg (α := ℝ) N]

/-- The initial squared distance fits strictly inside the natural
iteration budget, including when there are no coordinates. -/
theorem initial_bound (hN : Fintype.card E < N) (hx : ∀ e, 0 ≤ x e)
    (hcost : ∑ e, x e ≤ (Fintype.card E : ℝ)) :
    energy (fun e => ((D : ℝ) + N) * x e) (fun _ => 0) <
      ((N * ((D + N) * N) ^ 2 + 1 : ℕ) : ℝ) := by
  have hc : (Fintype.card E : ℝ) ≤ N := by exact_mod_cast hN.le
  let a := (D : ℝ) + N
  have ha : 0 ≤ a := by unfold a; positivity
  push_cast
  calc
    _ ≤ ∑ _e : E, (a * N) ^ 2 := by
      apply sum_le_sum
      intro e _
      have hxe := (single_le_sum (fun i _ => hx i) (mem_univ e)).trans (hcost.trans hc)
      rw [zero_sub,neg_sq]
      exact pow_le_pow_left₀ (mul_nonneg ha (hx e)) (mul_le_mul_of_nonneg_left hxe ha) _
    _ = (Fintype.card E : ℝ) * (a * N) ^ 2 := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ (N : ℝ) * (a * N) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ < _ := lt_add_of_pos_right _ zero_lt_one

end MAP.Approx
