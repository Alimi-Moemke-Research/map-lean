/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Jain
public import MAP.HalfBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix C. Rounding near half-integral vectors

Reserve two copies of each mandatory edge and up to two copies of each
paid label. The residual demand-four instance offers one more copy per
label. The support guarantee excludes purchases on labels with two
reserved copies. The resulting multiplicities decode to a half-integral
solution on the original labels.
-/

@[expose] public section
namespace MAP.Near

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type}

/-- Distance from the nearer endpoint for coordinates below a half. -/
noncomputable def D [Fintype E] (x : E → ℝ) : ℝ :=
  ∑ e ∈ univ.filter (fun e => 0 < x e ∧ x e < 1 / 2), min (x e) (1 / 2 - x e)

/-- Savings from coordinates above three quarters. -/
noncomputable def B [Fintype E] (x : E → ℝ) : ℝ :=
  ∑ e ∈ univ.filter (fun e => 3 / 4 < x e), (x e - 3 / 4)

noncomputable def reserve (t : ℝ) : ℕ := if t < 1 / 4 then 0 else if t ≤ 3 / 4 then 1 else 2
noncomputable def amount (t : ℝ) : ℝ := max (2 * t - reserve t) 0
noncomputable def cost (t : ℝ) : ℝ := if t < 1 / 4 then 2 / 3 else 1 / 3
noncomputable def fee (t : ℝ) : ℝ := if t < 1 / 4 then 0 else if t ≤ 3 / 4 then 2 / 3 else 1

/-- Twice a half-link costs four thirds. A unit link gets the saving of
one third in the half-integral bound. -/
noncomputable def charge (z : ℝ) : ℝ := (4 * z - (if z = 1 then 1 else 0)) / 3

theorem cost_pos (t : ℝ) : 0 < cost t := by unfold cost; split <;> norm_num

theorem amount_box {t : ℝ} (ht : t ≤ 1) : 0 ≤ amount t ∧ amount t ≤ 1 := by
  refine ⟨le_max_right ..,max_le ?_ zero_le_one⟩
  unfold reserve
  split_ifs <;> norm_num <;> linarith

theorem doubled (t : ℝ) : 2 * t ≤ (reserve t : ℝ) + amount t :=
  sub_le_iff_le_add'.mp (le_max_left ..)

/-- The factor two applies to the residual objective alone. -/
theorem fee_identity {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    fee t + 2 * (cost t * amount t) =
      4 / 3 * (t + (if 0 < t ∧ t < 1 / 2 then min t (1 / 2 - t) else 0)
        - (if 3 / 4 < t then t - 3 / 4 else 0)) := by
  rcases ht.eq_or_lt with h | hp
  · subst t
    norm_num [fee,cost,amount,reserve]
  by_cases h₁ : t < 1 / 4
  · have h₂ : t < 1 / 2 := by linarith
    have h₃ : ¬ 3 / 4 < t := by linarith
    simp only [fee,cost,amount,reserve,ite_eq_left h₁,ite_eq_right h₃,
      ite_eq_left (And.intro hp h₂),min_eq_left (show t ≤ 1 / 2 - t by linarith),
      Nat.cast_zero,sub_zero,max_eq_left (show 0 ≤ 2 * t by linarith)]
    ring
  by_cases h₂ : t < 1 / 2
  · have h₃ : t ≤ 3 / 4 := by linarith
    simp only [fee,cost,amount,reserve,ite_eq_right h₁,ite_eq_left h₃,ite_eq_right (not_lt.mpr h₃),
      ite_eq_left (And.intro hp h₂),min_eq_right (show 1 / 2 - t ≤ t by linarith),
      Nat.cast_one,max_eq_right (show 2 * t - 1 ≤ 0 by linarith)]
    ring
  have hn : ¬ (0 < t ∧ t < 1 / 2) := fun h => h₂ h.2
  by_cases h₃ : t ≤ 3 / 4
  · simp only [fee,cost,amount,reserve,ite_eq_right h₁,ite_eq_left h₃,ite_eq_right (not_lt.mpr h₃),
      ite_eq_right hn,Nat.cast_one,max_eq_left (show 0 ≤ 2 * t - 1 by linarith)]
    ring
  simp only [fee,cost,amount,reserve,ite_eq_right h₁,ite_eq_right h₃,ite_eq_left (lt_of_not_ge h₃),
    ite_eq_right hn,Nat.cast_ofNat,max_eq_right (show 2 * t - 2 ≤ 0 by linarith)]
  ring

variable [DecidableEq E] (x : E → ℝ) (P : Finset E)

noncomputable def point (e : E) : ℝ :=
  ((reserve (x e) : ℝ) + (if e ∈ P then 1 else 0)) / 2

/-- Each purchase increases the charge by its specified residual cost. -/
theorem point_spec (hx : ∀ e, x e ≤ 1) (hp : ∀ e ∈ P, 0 < amount (x e)) (e : E) :
    (point x P e = 0 ∨ point x P e = 1 / 2 ∨ point x P e = 1) ∧
    charge (point x P e) = fee (x e) + (if e ∈ P then cost (x e) else 0) := by
  by_cases h₁ : x e < 1 / 4
  · by_cases h : e ∈ P <;> norm_num [charge,point,fee,reserve,cost,h,h₁]
  by_cases h₂ : x e ≤ 3 / 4
  · by_cases h : e ∈ P <;> norm_num [charge,point,fee,reserve,cost,h,h₁,h₂]
  have hn : e ∉ P := by
    intro he
    have hh := hp e he
    simp only [amount,reserve,ite_eq_right h₁,ite_eq_right h₂,Nat.cast_ofNat,
      max_eq_right (show 2 * x e - 2 ≤ 0 by linarith [hx e])] at hh
    exact (lt_irrefl _ hh)
  norm_num [charge,point,fee,reserve,cost,hn,h₁,h₂]

variable [Fintype E]

omit [DecidableEq E] in
theorem charge_sum (z : E → ℝ) :
    3 * (∑ e, charge (z e)) = 4 * (∑ e, z e) - (Half.ones z).card := by
  simp only [charge,Half.ones,div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum,sum_boole]
  ring

theorem point_cost (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hp : ∀ e ∈ P, 0 < amount (x e))
    (hc : (∑ e ∈ P, cost (x e)) ≤ 2 * ∑ e, cost (x e) * amount (x e)) :
    ∑ e, charge (point x P e) ≤ 4 / 3 * ((∑ e, x e) + D x - B x) := by
  calc
    _ = (∑ e, fee (x e)) + ∑ e ∈ P, cost (x e) := by
      simp_rw [fun e => (point_spec x P (fun i => (hx i).2) hp e).2]
      rw [sum_add_distrib,sum_ite_mem,univ_inter]
    _ ≤ (∑ e, fee (x e)) + 2 * ∑ e, cost (x e) * amount (x e) :=
      add_le_add_right hc _
    _ = _ := by
      rw [mul_sum,← sum_add_distrib]
      simp_rw [fun e => fee_identity (hx e).1 (hx e).2]
      rw [← mul_sum,sum_sub_distrib,sum_add_distrib,D,B,sum_filter,sum_filter]

variable [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]

omit [DecidableEq E] [DecidableEq F] in
/-- Every residual cut receives at least twice the original mass. -/
theorem reserve_cut (G : Network V F E) (hx : G.CutBounds x) (S : Finset V)
    (hs : IsNonTrivialCut S) :
    (↑(4 : ℕ) : ℝ) ≤ (∑ _f ∈ edgeCut G.free S, (↑(2 : ℕ) : ℝ)) +
      (∑ e ∈ edgeCut G.paid S, (reserve (x e) : ℝ)) +
      ∑ e ∈ edgeCut G.paid S, amount (x e) := by
  have hh := sum_le_sum (s := edgeCut G.paid S) (fun e _ => doubled (x e))
  rw [← mul_sum,sum_add_distrib] at hh
  simp only [Nat.cast_ofNat,sum_const,nsmul_eq_mul]
  linarith only [hx S hs,hh]

omit [DecidableEq F] in
theorem point_feasible (G : Network V F E) (hx : ∀ e, x e ≤ 1)
    (hp : ∀ e ∈ P, 0 < amount (x e))
    (hcut : ∀ S, IsNonTrivialCut S → 4 ≤ (∑ _f ∈ edgeCut G.free S, (2 : ℕ)) +
      (∑ e ∈ edgeCut G.paid S, reserve (x e)) + (edgeCut G.paid S ∩ P).card) :
    G.LPFeasible (point x P) := by
  constructor
  · intro e
    rcases (point_spec x P hx hp e).1 with h | h | h <;> norm_num [h]
  intro S hs
  have hh : (4 : ℝ) ≤ (∑ _f ∈ edgeCut G.free S, (2 : ℝ)) +
      (∑ e ∈ edgeCut G.paid S, (reserve (x e) : ℝ)) + (edgeCut G.paid S ∩ P).card := by
    exact_mod_cast hcut S hs
  simp only [sum_const,nsmul_eq_mul] at hh
  simp only [point,div_eq_mul_inv,← sum_mul,sum_add_distrib,sum_boole,filter_mem_eq_inter]
  linarith only [hh]

/-- The cost bound of Corollary C.1 for arbitrary mandatory labels. -/
theorem bound (G : Network V F E) (x : E → ℝ)
    (hx : G.LPFeasible x) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 4 / 3 * ((∑ e, x e) + D x - B x) := by
  obtain ⟨P,hp,hc,hcut⟩ :=
    (Residual.jain 4).reserve G (fun _ => 2) (fun e => reserve (x e)) (fun e => amount (x e))
      (fun e => cost (x e)) (fun e => amount_box (hx.1 e).2)
      (reserve_cut x G hx.2) (fun e => cost_pos (x e))
  have ht := fun e => (hx.1 e).2
  obtain ⟨Q,hQ,_,hb⟩ := Half.half_integral_bound G (point x P)
    (point_feasible x P G ht hp hcut) (fun e => (point_spec x P ht hp e).1)
  exact ⟨Q,hQ,by linarith only [hb,charge_sum (point x P),point_cost x P hx.1 hp hc]⟩

omit [DecidableEq E] in
theorem B_nonneg : 0 ≤ B x :=
  sum_nonneg fun _ he => sub_nonneg.mpr (mem_filter.mp he).2.le

omit [DecidableEq E] in
theorem D_le_count :
    D x ≤ ((univ.filter fun e => 0 < x e ∧ x e < 1 / 2).card : ℝ) / 4 := by
  unfold D
  refine (sum_le_sum (g := fun _ => (1 : ℝ) / 4) ?_).trans_eq ?_
  · intro e _
    rcases le_total (x e) (1 / 4) with h | h
    · exact (min_le_left ..).trans h
    · exact (min_le_right ..).trans (by linarith)
  · rw [sum_const,nsmul_eq_mul]
    ring

/-- With no positive coordinate below a half, the distance term vanishes. -/
theorem no_small (G : Network V F E) (x : E → ℝ)
    (hx : G.LPFeasible x) (hlarge : ∀ e, 0 < x e → 1 / 2 ≤ x e) :
    ∃ Q : Finset E, G.Feasible Q ∧ (Q.card : ℝ) ≤ 4 / 3 * ∑ e, x e := by
  obtain ⟨Q,hQ,hc⟩ := bound G x hx
  have hd : D x = 0 := by
    refine sum_eq_zero fun e he => ?_
    obtain ⟨hp,hl⟩ := (mem_filter.mp he).2
    exact (hl.not_ge (hlarge e hp)).elim
  exact ⟨Q,hQ,by linarith only [hd,hc,B_nonneg x]⟩

/-- The finite inequalities underlying the necessary condition in
Appendix C. They apply to every feasible boxed vector. -/
theorem necessary (G : Network V F E) (x : E → ℝ)
    (hx : G.LPFeasible x) (I : ℝ) (hi : ∀ Q, G.Feasible Q → I ≤ Q.card) :
    3 / 4 * I - (∑ e, x e) ≤ D x - B x ∧
    3 * I - 4 * (∑ e, x e) ≤
      ((univ.filter fun e => 0 < x e ∧ x e < 1 / 2).card : ℝ) := by
  obtain ⟨Q,hQ,hc⟩ := bound G x hx
  constructor
  · linarith only [hi Q hQ,hc]
  · linarith only [hi Q hQ,hc,D_le_count x,B_nonneg x]

end MAP.Near
