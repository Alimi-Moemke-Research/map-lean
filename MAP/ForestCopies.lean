/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Jain
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding with a prescribed number of layers

For each paid label reserve an integral number of copies and offer a
fractional amount in each optional layer. Reserve r copies of every free
edge. Jain rounding at demand 2r gives integral multiplicities, which
become a boxed vector when divided by r.
-/

@[expose] public section
namespace MAP.Forest

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} (G : Network V F E) (r : ℕ)

private def layers : Network V (F ⊕ E) (E × Fin r) where
  free := Half.ends G
  paid i := G.paid i.1
  free_loopless := by
    rintro (f | e)
    · exact G.free_loopless f
    · exact G.paid_loopless e
  paid_loopless i := G.paid_loopless i.1

variable [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype F] [DecidableEq E] in
private theorem layers_cut (S : Finset V) :
    edgeCut (layers G r).paid S = edgeCut G.paid S ×ˢ (univ : Finset (Fin r)) := by
  ext i
  simp only [mem_product,mem_univ,and_true,mem_edgeCut,layers]

private def count (Q : Finset (E × Fin r)) (e : E) : ℕ :=
  (univ.filter fun i => (e,i) ∈ Q).card

omit [Fintype F] in
private theorem count_cut (S : Finset V) (Q : Finset (E × Fin r)) :
    (edgeCut (layers G r).paid S ∩ Q).card = ∑ e ∈ edgeCut G.paid S, count r Q e := by
  rw [layers_cut, ← filter_mem_eq_inter, card_filter, sum_product]
  exact sum_congr rfl fun e _ => (card_filter _ _).symm

private theorem count_cost (c : E → ℝ) (Q : Finset (E × Fin r)) :
    (∑ e, c e * count r Q e) = ∑ i ∈ Q, c i.1 := by
  rw [← univ_inter Q,← sum_ite_mem,Fintype.sum_prod_type]
  refine sum_congr rfl fun e _ => ?_
  rw [count,card_filter,Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun i _ => by by_cases h : (e,i) ∈ Q <;> simp [h]

omit [DecidableEq E] in
private theorem reserve_cut {x : E → ℝ} (hx : G.LPFeasible x)
    (a : E → ℕ) (z : E → Fin r → ℝ)
    (hdom : ∀ e, (r : ℝ) * x e ≤ a e + ∑ i, z e i)
    (S : Finset V) (hs : IsNonTrivialCut S) :
    ((2*r : ℕ) : ℝ) ≤
      (∑ i ∈ edgeCut (layers G r).free S, ((Sum.elim (fun _ => r) a i : ℕ) : ℝ)) +
      (∑ _i ∈ edgeCut (layers G r).paid S, ((0 : ℕ) : ℝ)) +
      ∑ i ∈ edgeCut (layers G r).paid S, z i.1 i.2 := by
  have he := sum_le_sum (s := edgeCut G.paid S) (fun e _ => hdom e)
  rw [← mul_sum,sum_add_distrib] at he
  rw [layers_cut,show (layers G r).free = Half.ends G from rfl,
    Half.cut_ends,sum_disjSum]
  simp only [Sum.elim_inl,Sum.elim_inr,Nat.cast_zero,sum_const_zero,add_zero,
    sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
  rw [sum_product]
  linarith only [he,mul_le_mul_of_nonneg_left (hx.2 S hs) (Nat.cast_nonneg (α := ℝ) r)]

private theorem decode_cut (hr : 0 < (r : ℝ)) (a : E → ℕ) (Q : Finset (E × Fin r))
    (S : Finset V)
    (hd : 2*r ≤ (∑ i ∈ edgeCut (layers G r).free S, Sum.elim (fun _ => r) a i) +
      (∑ _i ∈ edgeCut (layers G r).paid S, (0 : ℕ)) +
      (edgeCut (layers G r).paid S ∩ Q).card) :
    2 ≤ ((edgeCut G.free S).card : ℝ) +
      ∑ e ∈ edgeCut G.paid S, (((a e + count r Q e : ℕ) : ℝ) / r) := by
  rw [count_cut,show (layers G r).free = Half.ends G from rfl,Half.cut_ends,sum_disjSum] at hd
  simp only [sum_const_zero,add_zero,Sum.elim_inl,Sum.elim_inr,sum_const,smul_eq_mul] at hd
  have hc : 2*r ≤ (edgeCut G.free S).card * r +
      ∑ e ∈ edgeCut G.paid S, (a e + count r Q e) := by
    rwa [sum_add_distrib,← add_assoc]
  apply (mul_le_mul_iff_left₀ hr).mp
  rw [add_mul,sum_mul]
  simp only [div_mul_cancel₀ _ hr.ne']
  exact_mod_cast hc

/-- Zero-value layers cannot be bought, so the support bound enforces
the box constraints on the decoded vector. -/
theorem round_layers {x : E → ℝ} (hx : G.LPFeasible x) (hr : 1 ≤ r)
    (a : E → ℕ) (z : E → Fin r → ℝ) (c : E → ℝ)
    (hz : ∀ e i, 0 ≤ z e i ∧ z e i ≤ 1) (hc : ∀ e, 0 < c e)
    (hbox : ∀ e, a e + (univ.filter fun i => 0 < z e i).card ≤ r)
    (hdom : ∀ e, (r : ℝ) * x e ≤ a e + ∑ i, z e i) :
    ∃ m : E → ℕ, G.LPFeasible (fun e => (m e : ℝ) / r) ∧
      (∑ e, c e * m e) ≤ ∑ e, c e * (a e + 2 * ∑ i, z e i) := by
  classical
  obtain ⟨Q,hq,hcost,hcut⟩ :=
    (Residual.jain (2*r)).reserve (layers G r) (Sum.elim (fun _ => r) a) (fun _ => 0)
      (fun i => z i.1 i.2) (fun i => c i.1) (fun _ => hz _ _)
      (reserve_cut G r hx a z hdom) (fun _ => hc _)
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  refine ⟨fun e => a e + count r Q e, ⟨?_,fun S hs => decode_cut G r hr' a Q S (hcut S hs)⟩,?_⟩
  · intro e
    have hl : count r Q e ≤ (univ.filter fun i => 0 < z e i).card := by
      apply card_le_card
      exact fun i hi => mem_filter.mpr ⟨mem_univ _,hq _ (mem_filter.mp hi).2⟩
    refine ⟨div_nonneg (Nat.cast_nonneg _) hr'.le,(div_le_iff₀ hr').mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (Nat.add_le_add_left hl (a e)).trans (hbox e)
  · simp only [Nat.cast_add,mul_add,sum_add_distrib]
    apply add_le_add_right
    rw [count_cost]
    rw [Fintype.sum_prod_type] at hcost
    refine hcost.trans_eq ?_
    rw [mul_sum]
    refine sum_congr rfl fun e _ => ?_
    change 2 * (∑ i, c e * z e i) = _
    rw [← mul_sum]
    ring

end MAP.Forest
