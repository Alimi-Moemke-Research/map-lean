/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LaminarCount
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Counting selected shores by local charges

A leaf needs two units, and a node with a single child needs one
unit outside that child. At a branching node the children suffice.
Summing gives a bound on the number of shores without partitioning
the inclusion tree into chains.
-/

@[expose] public section
namespace MAP.Laminar

open Finset

variable {V : Type} [Fintype V] [DecidableEq V] {M : Finset (Finset V)}
    (hl : IsLaminar M) (hne : ∀ S ∈ M, S.Nonempty)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (leaf : ∀ S ∈ M, 2 ≤ ∑ v ∈ S, w v)
    (single : ∀ S ∈ M, ∀ T ∈ children M S, 1 ≤ ∑ v ∈ S \ T, w v)

include hl hw leaf single in
omit [Fintype V] in
theorem node_charge (S : Finset V) (hs : S ∈ M) :
    2 + (∑ T ∈ children M S, ∑ v ∈ T, w v) ≤
      ((children M S).card : ℝ) + ∑ v ∈ S, w v := by
  by_cases hh : 2 ≤ (children M S).card
  · have hc : (2 : ℝ) ≤ (children M S).card := by exact_mod_cast hh
    apply add_le_add hc
    change (∑ T ∈ children M S, ∑ v ∈ id T, w v) ≤ _
    rw [← sum_biUnion (children_disjoint hl S)]
    exact sum_le_sum_of_subset_of_nonneg (children_union_subset M S) (fun v _ _ => hw v)
  by_cases hz : (children M S).card = 0
  · rw [card_eq_zero.mp hz,card_empty,Nat.cast_zero,zero_add,sum_empty,add_zero]
    exact leaf S hs
  obtain ⟨T,ht⟩ := card_eq_one.mp (show (children M S).card = 1 by omega)
  have hc : T ∈ children M S := by simp [ht]
  rw [ht,sum_singleton,card_singleton,Nat.cast_one]
  linarith only [single S hs T hc,sum_sdiff (f := w) (child_ssubset hc).1]

include hl hne hw leaf single in
theorem card_le_charge : (M.card : ℝ) ≤ ∑ v, w v := by
  have h := sum_le_sum (fun S hs => node_charge hl hw leaf single S hs)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_add_distrib] at h
  have cover : (∑ S ∈ roots M, ∑ v ∈ S, w v) ≤ ∑ v, w v := by
    change (∑ T ∈ roots M, ∑ v ∈ id T, w v) ≤ _
    rw [← sum_biUnion (roots_disjoint hl)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hw v)
  have hc := sum_nodes hl hne (fun _ => (1 : ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  have hn := sum_nodes hl hne (fun S => ∑ v ∈ S, w v)
  linarith only [hc,hn,h,cover,Nat.cast_nonneg (α := ℝ) (roots M).card]

end MAP.Laminar
