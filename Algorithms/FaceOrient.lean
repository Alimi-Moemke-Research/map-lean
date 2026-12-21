/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceOps
public import FaceNorm
public import KernelDirection
public import KernelTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.GetD

/-!
# Choosing a sign for the integral direction

A negative objective slope forces a negative coordinate because the
cost coefficients are nonnegative. At zero slope we choose the sign
directly so that a nonzero direction still has a negative coordinate.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset Turing.MultiTapeTM

def orient (cost v : Vec) : Vec :=
  if dot cost v > 0 then v.map Neg.neg
  else if dot cost v < 0 then v
  else if v.any (fun z => decide (z < 0)) then v
  else v.map Neg.neg

def direction (n : ℕ) (cost : Vec) (rs : List Vec) : Vec :=
  orient cost (kernelVec n rs)

@[fun_prop] theorem orient_polytime :
    ComputableInPolyTime (fun x : Vec × Vec => orient x.1 x.2)
      (encProd encVec encVec) encVec := by
  unfold orient
  fun_prop

@[fun_prop] theorem direction_polytime :
    ComputableInPolyTime (fun x : ℕ × Vec × List Vec => direction x.1 x.2.1 x.2.2)
      (encProd encUnary (encProd encVec (encList encVec))) encVec := by
  unfold direction
  fun_prop

theorem orient_cases (cost v : Vec) : orient cost v = v ∨ orient cost v = v.map Neg.neg := by
  unfold orient
  split_ifs <;> simp

theorem direction_norm (n : ℕ) (cost : Vec) (rs : List Vec) :
    norm (direction n cost rs) = norm (kernelVec n rs) := by
  unfold direction
  rcases orient_cases cost (kernelVec n rs) with h | h <;> rw [h]
  exact norm_neg _

@[simp] theorem direction_eq_nil_iff (n : ℕ) (cost : Vec) (rs : List Vec) :
    direction n cost rs = [] ↔ kernelVec n rs = [] := by
  unfold direction
  rcases orient_cases cost (kernelVec n rs) with h | h <;> simp [h]

private theorem get_neg (v : Vec) (i : ℕ) :
    (v.map Neg.neg).getD i 0 = -v.getD i 0 := by
  simpa only [neg_zero] using List.getD_map v 0 (n := i) Neg.neg

theorem dot_neg (u v : Vec) : dot u (v.map Neg.neg) = -dot u v := by
  simp only [dot_eq (u := u) rfl,get_neg,mul_neg,sum_neg_distrib]

private theorem negative_of_slope {cost v : Vec} {n : ℕ} (hcost : cost.length = n)
    (hn : ∀ z ∈ cost, 0 ≤ z) (hs : dot cost v < 0) : ∃ i : Fin n, v.getD i.val 0 < 0 := by
  by_contra! h
  apply hs.not_ge
  rw [dot_eq hcost]
  refine sum_nonneg fun i _ => mul_nonneg (hn _ ?_) (h i)
  rw [List.getD_eq_getElem _ _ (hcost.symm ▸ i.isLt)]
  exact List.getElem_mem _

theorem orient_spec {cost v : Vec} {n : ℕ} (hcost : cost.length = n)
    (hn : ∀ z ∈ cost, 0 ≤ z) (hv : v.length = n) (hne : ∃ i : Fin n, v.getD i.val 0 ≠ 0) :
    (∃ i : Fin n, (orient cost v).getD i.val 0 < 0) ∧ dot cost (orient cost v) ≤ 0 := by
  rcases lt_trichotomy (dot cost v) 0 with h | h | h
  · rw [orient,ite_eq_right h.not_gt,ite_eq_left h]
    exact ⟨negative_of_slope hcost hn h,h.le⟩
  · by_cases ha : v.any (fun z => decide (z < 0)) = true
    · simp only [orient,h,lt_self_iff_false,ite_false,ha,ite_true]
      obtain ⟨z,hz,hneg⟩ := List.any_eq_true.mp ha
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hz
      refine ⟨⟨⟨i,hv ▸ hi⟩,?_⟩,le_rfl⟩
      simpa only [List.getD_eq_getElem _ _ hi] using of_decide_eq_true hneg
    · obtain ⟨i,hi⟩ := hne
      have hnonneg : 0 ≤ v.getD i.val 0 := by
        by_contra! hneg
        apply ha
        refine List.any_eq_true.mpr ⟨_,?_,decide_eq_true hneg⟩
        rw [List.getD_eq_getElem _ _ (hv.symm ▸ i.isLt)]
        exact List.getElem_mem _
      simp only [orient,h,lt_self_iff_false,ite_false,ha,Bool.false_eq_true,dot_neg,neg_zero]
      exact ⟨⟨i,by rw [get_neg]; exact neg_neg_of_pos (lt_of_le_of_ne hnonneg hi.symm)⟩,le_rfl⟩
  · rw [orient,ite_eq_left h]
    have hs : dot cost (v.map Neg.neg) < 0 := by rw [dot_neg]; exact neg_neg_of_pos h
    exact ⟨negative_of_slope hcost hn hs,hs.le⟩

/-- A nonzero output preserves all tight equations and points toward
a coordinate bound without increasing the objective. -/
theorem direction_spec (n : ℕ) (cost : Vec) (rs : List Vec) (hcost : cost.length = n)
    (hn : ∀ z ∈ cost, 0 ≤ z) (hr : ∀ r ∈ rs, r.length = n) :
    let d := direction n cost rs
    (d = [] ∧ ∀ y : Fin n → ℝ, (∀ r ∈ rs,
      ∑ i : Fin n, (r.getD i.val 0 : ℝ) * y i = 0) → y = 0) ∨
    (d.length = n ∧ (∃ i : Fin n, d.getD i.val 0 < 0) ∧ dot cost d ≤ 0 ∧
      ∀ r ∈ rs, dot r d = 0) := by
  rcases kernelVec_spec n rs hr with ⟨hz,he⟩ | ⟨hv,hne,he⟩
  · exact .inl ⟨(direction_eq_nil_iff n cost rs).mpr he,hz⟩
  · obtain ⟨hi,hs⟩ := orient_spec hcost hn hv hne
    refine .inr ⟨?_,hi,hs,?_⟩
    · rcases orient_cases cost (kernelVec n rs) with h | h <;> simp [direction,h,hv]
    · intro r hr'
      have hd : dot r (kernelVec n rs) = 0 := by rw [dot_eq (hr r hr')]; exact he r hr'
      rcases orient_cases cost (kernelVec n rs) with h | h <;> simp [direction,h,dot_neg,hd]

end MAP.Backend.Face
