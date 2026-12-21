/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Price prefixes with deterministic tie breaking

The ranks of the labels in a finite set are distinct, so each nonempty
cardinality occurs at a pivot. Every label added by replacing an arbitrary
set by this prefix costs at least as much as every label lost.
-/

@[expose] public section
namespace MAP.Backend

open Finset

theorem prefix_dominates {E : Type} [DecidableEq E] (S T : Finset E)
    (c key : E → ℕ) (hinj : Function.Injective key) (hsub : T ⊆ S) (hne : T.Nonempty) :
    ∃ p ∈ S, let A := S.filter fun e => c p < c e ∨ (c p = c e ∧ key e ≤ key p)
      A.card = T.card ∧ (∑ e ∈ T, (c e : ℝ)) ≤ ∑ e ∈ A, (c e : ℝ) := by
  let A (p : E) := S.filter fun e => c p < c e ∨ (c p = c e ∧ key e ≤ key p)
  have self (p) (hp : p ∈ S) : p ∈ A p :=
    mem_filter.mpr ⟨hp,.inr ⟨rfl,le_rfl⟩⟩
  have pos (p) (hp : p ∈ S) : 0 < (A p).card := card_pos.mpr ⟨p,self p hp⟩
  have ordered (p q) (hq : q ∈ S)
      (hpq : c q < c p ∨ (c q = c p ∧ key p < key q)) : (A p).card < (A q).card := by
    refine card_lt_card ⟨?_,?_⟩
    · intro e he
      obtain ⟨heS,he⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨heS,by omega⟩
    · intro h
      have := (mem_filter.mp (h (self q hq))).2
      omega
  let rank (p : E) := (A p).card - 1
  have hr : Set.InjOn rank ↑S := by
    intro p hp q hq he
    unfold rank at he
    have h₁ := pos p hp
    have h₂ := pos q hq
    have h₃ := mt (ordered p q hq) (by omega)
    have h₄ := mt (ordered q p hp) (by omega)
    exact hinj (by omega)
  have hall : S.image rank = range S.card := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      have hl : (A p).card ≤ S.card := card_le_card (filter_subset _ _)
      have := pos p hp
      rw [mem_range]
      unfold rank
      omega
    · rw [card_range,card_image_of_injOn hr]
  have ht := card_pos.mpr hne
  have hidx : T.card - 1 ∈ S.image rank := by
    rw [hall,mem_range]
    have := card_le_card hsub
    omega
  obtain ⟨p,hp,he⟩ := mem_image.mp hidx
  have heq : (A p).card = T.card := by
    have := pos p hp
    unfold rank at he
    omega
  refine ⟨p,hp,heq,?_⟩
  let C := T ∩ A p
  have htC : C ⊆ T := inter_subset_left
  have haC : C ⊆ A p := inter_subset_right
  have hcard : (T \ C).card = (A p \ C).card := by
    have h₁ := card_sdiff_add_card_eq_card htC
    have h₂ := card_sdiff_add_card_eq_card haC
    omega
  change (∑ e ∈ T, (c e : ℝ)) ≤ ∑ e ∈ A p, (c e : ℝ)
  rw [← sum_sdiff htC,← sum_sdiff haC]
  apply add_le_add_left
  calc
    _ ≤ ∑ _e ∈ T \ C, (c p : ℝ) := by
      refine sum_le_sum fun e he => Nat.cast_le.mpr ?_
      obtain ⟨heT,heC⟩ := mem_sdiff.mp he
      exact le_of_not_gt fun h => heC
        (mem_inter.mpr ⟨heT,mem_filter.mpr ⟨hsub heT,.inl h⟩⟩)
    _ = ∑ _e ∈ A p \ C, (c p : ℝ) := by rw [sum_const,sum_const,hcard]
    _ ≤ _ := by
      refine sum_le_sum fun e he => Nat.cast_le.mpr ?_
      have := (mem_filter.mp (mem_sdiff.mp he).1).2
      omega

end MAP.Backend
