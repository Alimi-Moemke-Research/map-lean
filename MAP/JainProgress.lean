/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BasicPointCore
public import MAP.TightRowsCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Progress and cost in iterative cut rounding

A purchased link contributes its cost to the potential. Other links
contribute twice their fractional cost. A change of point that freezes
existing purchases and does not increase cost leaves enough potential
to round every coordinate of value at least one half up to one.
-/

@[expose] public section
noncomputable section
namespace MAP.JainProgress

open Finset MAP.BasicPoint MAP.TightRows Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} {x y c : E → ℝ}

/-- Purchase all links with value at least one half. -/
def bumped (y : E → ℝ) (e : E) : ℝ := if 1 / 2 ≤ y e then 1 else y e

theorem bumped_box (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1) :
    ∀ e, 0 ≤ bumped y e ∧ bumped y e ≤ 1 := by
  intro e
  unfold bumped
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact hy e

theorem bumped_frozen (hf : ∀ e, x e = 0 ∨ x e = 1 → y e = x e) :
    ∀ e, x e = 0 ∨ x e = 1 → bumped y e = x e := by
  intro e he
  rw [bumped,hf e he]
  rcases he with h | h <;> norm_num [h]

variable [Fintype E]

def potential (c x : E → ℝ) : ℝ :=
  ∑ e, if x e = 1 then c e else 2 * c e * x e

def selection (x : E → ℝ) : Finset E := univ.filter fun e => x e = 1

@[simp] theorem mem_selection {e : E} : e ∈ selection x ↔ x e = 1 := by simp [selection]

theorem potential_le (x : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    potential c x ≤ 2 * ∑ e, c e * x e := by
  rw [potential,mul_sum]
  refine sum_le_sum fun e _ => ?_
  split
  next h => rw [h]; linarith only [hc e]
  next => rw [mul_assoc]

theorem potential_bumped (hc : ∀ e, 0 ≤ c e)
    (hcost : (∑ e, c e * y e) ≤ ∑ e, c e * x e)
    (hf : ∀ e, x e = 0 ∨ x e = 1 → y e = x e) :
    potential c (bumped y) ≤ potential c x := by
  have h : potential c (bumped y) - potential c x ≤
      2 * (∑ e, c e * y e) - 2 * (∑ e, c e * x e) := by
    rw [potential,potential,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_le_sum fun e _ => ?_
    by_cases h1 : x e = 1
    · rw [bumped_frozen hf e (.inr h1),hf e (.inr h1)]
      simp only [sub_self,le_refl]
    rw [ite_eq_right h1,mul_assoc 2 (c e) (x e)]
    refine sub_le_sub ?_ le_rfl
    by_cases hh : 1 / 2 ≤ y e
    · rw [bumped,ite_eq_left hh,ite_eq_left rfl]
      linarith only [mul_le_mul_of_nonneg_left hh (hc e)]
    · have hne : y e ≠ 1 := by linarith
      rw [bumped,ite_eq_right hh,ite_eq_right hne,mul_assoc]
  linarith only [h,hcost]

private theorem fractional_subset (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hf : ∀ e, x e = 0 ∨ x e = 1 → y e = x e) :
    fractional y ⊆ fractional x := by
  intro e he
  obtain ⟨h0,h1⟩ := mem_fractional.mp he
  exact mem_fractional.mpr ⟨lt_of_le_of_ne (hx e).1 fun h =>
    h0.ne' ((hf e (.inl h.symm)).trans h.symm),
    lt_of_le_of_ne (hx e).2 fun h => h1.ne ((hf e (.inr h)).trans h)⟩

/-- Either a move reaches an integral point or a strictly fractional
coordinate becomes a purchased link. In both cases the number of
fractional coordinates decreases whenever it was positive. -/
theorem fractional_lt (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hf : ∀ e, x e = 0 ∨ x e = 1 → y e = x e)
    (hheavy : (∀ e, y e = 0 ∨ y e = 1) ∨ ∃ e, 1 / 2 ≤ y e ∧ y e < 1)
    (hne : (fractional x).Nonempty) :
    (fractional (bumped y)).card < (fractional x).card := by
  apply card_lt_card
  refine ⟨fractional_subset hx (bumped_frozen hf),?_⟩
  intro hsub
  rcases hheavy with h | ⟨e,he,hlt⟩
  · obtain ⟨e,he⟩ := hne
    have hu := mem_fractional.mp (hsub he)
    rcases h e with h0 | h0 <;> norm_num [bumped,h0] at hu
  · have hey : e ∈ fractional y := mem_fractional.mpr ⟨by linarith only [he],hlt⟩
    have hu := (mem_fractional.mp (hsub (fractional_subset hx hf hey))).2
    rw [bumped,ite_eq_left he] at hu
    exact lt_irrefl _ hu

theorem integral_of_empty (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (he : fractional x = ∅) : ∀ e, x e = 0 ∨ x e = 1 := by
  intro e
  by_contra! h
  have hm := mem_fractional.mpr
    ⟨lt_of_le_of_ne (hx e).1 (Ne.symm h.1),lt_of_le_of_ne (hx e).2 h.2⟩
  rw [he] at hm
  exact notMem_empty _ hm

theorem selection_cost (c : E → ℝ) (hint : ∀ e, x e = 0 ∨ x e = 1) :
    (∑ e ∈ selection x, c e) = potential c x := by
  rw [selection,sum_filter,potential]
  refine sum_congr rfl fun e _ => ?_
  rcases hint e with h | h <;> simp [h]

variable [Fintype V] [Fintype F] [DecidableEq V] {G : Network V F E} {k : ℕ}

theorem bumped_safe (hy : ∀ e, 0 ≤ y e ∧ y e ≤ 1) (hs : Safe G y k) :
    Safe G (bumped y) k := by
  intro S hS
  refine (hs S hS).trans (add_le_add_right (sum_le_sum fun e _ => ?_) _)
  unfold bumped
  split
  · exact (hy e).2
  · exact le_rfl

theorem selection_safe [DecidableEq E] (hint : ∀ e, x e = 0 ∨ x e = 1) (hs : Safe G x k) :
    ∀ S, IsNonTrivialCut S →
      k ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ selection x).card := by
  intro S hS
  have hc : (∑ e ∈ edgeCut G.paid S, x e) = ((edgeCut G.paid S ∩ selection x).card : ℝ) := by
    rw [← filter_mem_eq_inter,← sum_boole]
    refine sum_congr rfl fun e _ => ?_
    simp only [mem_selection]
    rcases hint e with h | h <;> simp [h]
  have h := hs S hS
  rw [capacity,hc] at h
  exact_mod_cast h

end MAP.JainProgress
end
