/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Promote
public import MAP.Residual
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Iterative rounding with a common cut demand

It suffices to find a cost-preserving or cheaper point having either
empty support or a coordinate at least one half. Each purchase reduces
the number of optional labels, independently of the mandatory graph.
-/

@[expose] public section
namespace MAP.Residual

open Finset MAP.TightRows Cslib.Multigraph Cslib.WeightedCut

def HeavyPoint (k : ℕ) : Prop :=
  ∀ (V F E : Type) [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E) (x c : E → ℝ),
    (∀ e, 0 ≤ x e ∧ x e ≤ 1) → Safe G x k → (∀ e, 0 < c e) →
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧ Safe G y k ∧
      (∑ e, c e * y e) ≤ (∑ e, c e * x e) ∧ ((∀ e, y e = 0) ∨ ∃ e, 1 / 2 ≤ y e)

theorem HeavyPoint.round {k : ℕ} (heavy : HeavyPoint k) : Jain k := by
  suffices aux : ∀ n : ℕ, ∀ (V F E : Type) [Fintype V] [Fintype F] [Fintype E]
      [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E) (x c : E → ℝ),
      Fintype.card E ≤ n → (∀ e, 0 ≤ x e ∧ x e ≤ 1) → Safe G x k → (∀ e, 0 < c e) →
      ∃ P : Finset E, (∑ e ∈ P, c e) ≤ 2 * ∑ e, c e * x e ∧
        ∀ S, IsNonTrivialCut S → k ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ P).card by
    intro V F E _ _ _ _ _ _ G x c hx hs hc
    exact aux _ V F E G x c le_rfl hx hs hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V F E _ _ _ _ _ _ G x c hn hx hs hc
    obtain ⟨y,hy,hs',hb,hy0 | ⟨a,ha⟩⟩ := heavy V F E G x c hx hs hc
    · refine ⟨∅,?_,?_⟩
      · simp only [hy0,mul_zero,sum_const_zero] at hb
        rw [sum_empty]
        linarith
      · intro S hS
        have h := hs' S hS
        simp only [capacity,hy0,sum_const_zero,add_zero] at h
        rw [inter_empty,card_empty,Nat.add_zero]
        exact_mod_cast h
    · obtain ⟨P,hP,hcut⟩ := ih (Fintype.card (Rest a)) (lt_of_lt_of_le (rest_lt a) hn)
        V (F ⊕ Unit) (Rest a) (purchase G a) (fun e => y e.val) (fun e => c e.val)
        le_rfl (fun e => hy e.val) (safe_after G a hs' (hy a).2) (fun e => hc e.val)
      refine ⟨insert a (P.map (remaining a)),?_,fun S hS => ?_⟩
      · exact (cost_after a c y P (hc a).le ha hP).trans
          (mul_le_mul_of_nonneg_left hb (by norm_num))
      · rw [← lift_after]
        exact hcut S hS

end MAP.Residual
