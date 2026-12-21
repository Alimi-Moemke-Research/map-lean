/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleJoinCore
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An odd-cut feasible vector for the short-cycle join

Give every free label capacity 1/3 and each paid label two thirds of
its fractional value. Transfer parallel paid capacities to a free copy
with the same ends. The transfer preserves all cut capacities.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E) (z : E → ℝ)

def redirect (e : E) : F ⊕ E :=
  if h : ∃ f, G.paid e = G.free f then .inl h.choose else .inr e

omit [Fintype V] [Fintype E] [DecidableEq F] [DecidableEq E] in
theorem ends_redirect (e : E) : ends G (redirect G e) = G.paid e := by
  unfold redirect
  split
  next h => exact h.choose_spec.symm
  next => rfl

def capacity (k : F ⊕ E) : ℝ :=
  Sum.elim (fun _ => 1 / 3) (fun _ => 0) k +
  ∑ e, if redirect G e = k then 2 / 3 * z e else 0

omit [Fintype V] in
theorem capacity_nonneg (hz : ∀ e, 0 ≤ z e) (k : F ⊕ E) : 0 ≤ capacity G z k := by
  refine add_nonneg ?_ (sum_nonneg fun e _ => ?_)
  · cases k <;> norm_num
  · split
    · exact mul_nonneg (by norm_num) (hz e)
    · exact le_rfl

omit [Fintype V] in
theorem capacity_right (e : E) :
    capacity G z (.inr e) = if ∃ f, G.paid e = G.free f then 0 else 2 / 3 * z e := by
  have he (i : E) : redirect G i = .inr e ↔ i = e ∧ ¬ ∃ f, G.paid e = G.free f := by
    unfold redirect
    split
    next h =>
      have hn : i = e → ∃ f, G.paid e = G.free f := by rintro rfl; exact h
      simp only [Sum.inl_ne_inr,false_iff]
      exact fun he => he.2 (hn he.1)
    next h => simp only [Sum.inr.injEq]; exact ⟨by rintro rfl; exact ⟨rfl,h⟩,And.left⟩
  simp only [capacity,Sum.elim_inr,zero_add,he]
  by_cases h : ∃ f, G.paid e = G.free f <;> simp [h]

omit [Fintype V] in
theorem supported {J : Finset (F ⊕ E)} (hpos : ∀ k ∈ J, 0 < capacity G z k) :
    J.toRight ⊆ external G z := by
  intro e he
  have h := hpos (.inr e) (mem_toRight.mp he)
  rw [capacity_right] at h
  split at h
  next => exact (lt_irrefl _ h).elim
  next hn => exact (mem_external G z).mpr ⟨by linarith,not_exists.mp hn⟩

omit [Fintype V] in
theorem capacity_sum (p : F ⊕ E → ℝ) :
    (∑ k, p k * capacity G z k) =
    (∑ f, p (.inl f) * (1 / 3)) + ∑ e, p (redirect G e) * (2 / 3 * z e) := by
  simp only [capacity,mul_add,sum_add_distrib]
  congr 1
  · rw [Fintype.sum_sum_type]
    simp
  · simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => by simp

theorem capacity_cut (S : Finset V) :
    (∑ k ∈ edgeCut (ends G) S, capacity G z k) =
    ((edgeCut G.free S).card : ℝ) / 3 + 2 / 3 * ∑ e ∈ edgeCut G.paid S, z e := by
  rw [← Join.row_sum,capacity_sum]
  have hfree (f : F) : Join.row (ends G) S (.inl f) = Join.row G.free S f := by
    simp only [Join.row,mem_edgeCut,ends,Half.ends,Sum.elim_inl]
  have hpaid (e : E) : Join.row (ends G) S (redirect G e) = Join.row G.paid S e := by
    simp only [Join.row,mem_edgeCut,ends_redirect]
  simp only [hfree,hpaid]
  rw [Join.row_sum G.free (fun _ => 1 / 3),Join.row_sum G.paid (fun e => 2 / 3 * z e),
    sum_const,nsmul_eq_mul,← mul_sum]
  ring

theorem capacity_safe (hp : ∀ v, (incidence G.free v).card = 1)
    (hz : ∀ e, 0 ≤ z e) (hb : G.CutBounds z) :
    Join.Safe (ends G) univ (capacity G z) := by
  intro S hs
  rw [inter_univ] at hs
  rw [capacity_cut]
  have hodd := parity G hp S
  by_cases h1 : (edgeCut G.free S).card = 1
  · have hn : IsNonTrivialCut S := by
      refine ⟨card_pos.mp (by omega),?_⟩
      intro he
      rw [he,card_univ,perfect_card G hp] at hs
      omega
    have hc := hb S hn
    rw [h1,Nat.cast_one] at hc ⊢
    linarith
  have h3 : (3 : ℝ) ≤ (edgeCut G.free S).card := by
    exact_mod_cast (show 3 ≤ (edgeCut G.free S).card by omega)
  have hn := sum_nonneg (s := edgeCut G.paid S) fun e _ => hz e
  linarith

end MAP.CycleJoin
