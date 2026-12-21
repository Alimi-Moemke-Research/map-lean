/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GridCore
public import GridDecode

/-!
# Feasibility along the grid search

The current vector and the best feasible vector have one nonnegative
numerator per paid label. Initially the best vector buys every label.
A cheaper trial replaces it only after passing the separation test.
-/

@[expose] public section
namespace MAP.Backend.Grid

open Finset

variable (I : Input) (h : Valid I)

def Good (v : Face.Vec) : Prop :=
  v.length = I.2.2.length ∧ ∀ i : Fin I.2.2.length, 0 ≤ v.getD i.val 0

def Inv (s : State) : Prop :=
  Good I s.1 ∧ Good I s.2 ∧ (network I h).CutBounds (Face.decode I h (s.2,D I))

theorem raw_nonneg (v : Face.Vec) (hv : Good I v) :
    ∀ e, 0 ≤ raw I h v e := by
  intro e
  obtain ⟨i,rfl⟩ := (Face.indexEquiv I.2.2 h.2).surjective e
  rw [raw_get]
  exact Int.cast_nonneg (hv.2 i)

theorem raw_start : raw I h (start I).1 = fun _ => 0 := by
  funext e
  obtain ⟨i,rfl⟩ := (Face.indexEquiv I.2.2 h.2).surjective e
  rw [raw_get]
  simp [start,List.getD,i.isLt]

theorem raw_start_best : raw I h (start I).2 = fun _ => (D I : ℝ) := by
  funext e
  obtain ⟨i,rfl⟩ := (Face.indexEquiv I.2.2 h.2).surjective e
  rw [raw_get]
  simp [start,List.getD,i.isLt]

include h in
theorem start_cost :
    ((start I).2.sum : ℝ) = (D I : ℝ) * Fintype.card (Entry I.2.2) := by
  rw [raw_sum I h (start I).2 (by simp [start]),raw_start_best,sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem start_inv (hi : (network I h).IsInstance) : Inv I h (start I) := by
  refine ⟨⟨by simp [start],fun i => ?_⟩,⟨by simp [start],fun i => ?_⟩,?_⟩
  · simp [start,List.getD,i.isLt]
  · simp [start,List.getD,i.isLt]
  have hd : (D I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (D_pos I).ne'
  rw [decode_eq,raw_start_best]
  intro S hS
  have hf := hi.2.2 S hS
  rw [inter_univ] at hf
  simp only [div_self hd,sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hf

private theorem good_lower (v : Face.Vec) (hv : Good I v) : Good I (lower v) := by
  refine ⟨by simp [lower,hv.1],fun i => ?_⟩
  have hi : i.val < v.length := hv.1.symm ▸ i.isLt
  simp [lower,List.getD,hi]

private theorem good_raise (v : Face.Vec) (hv : Good I v) :
    Good I (Face.combine v (Face.cutSep I 2 (v,D I)).1 1 1) := by
  refine ⟨(Face.combine_length ..).trans hv.1,fun i => ?_⟩
  have hi : i.val < v.length := hv.1.symm ▸ i.isLt
  rw [Face.combine_get hi,one_mul,one_mul]
  refine add_nonneg (hv.2 i) ?_
  let a := (Face.cutSep I 2 (v,D I)).1
  change 0 ≤ a.getD i.val 0
  by_cases hlt : i.val < a.length
  · have hm : a.getD i.val 0 ∈ a := by simp [List.getD,hlt]
    rcases cutSep_small I v _ hm with he | he
    · exact he.symm.le
    · exact zero_le_one.trans he.symm.le
  · simp [List.getD,Nat.le_of_not_gt hlt]

theorem step_inv (s : State) (hs : Inv I h s) : Inv I h (step I s) := by
  dsimp only [step]
  split
  · exact ⟨good_raise I s.1 hs.1,hs.2⟩
  next hslack =>
    refine ⟨good_lower I s.1 hs.1,?_⟩
    split
    · exact ⟨hs.1,cut_ok I h s.1 hs.1.1 hs.1.2 (le_of_not_gt hslack)⟩
    · exact hs.2

theorem run_inv (hi : (network I h).IsInstance) (n : ℕ) :
    Inv I h ((step I)^[n] (start I)) := by
  induction n with
  | zero => exact start_inv I h hi
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step_inv I h _ ih

end MAP.Backend.Grid
