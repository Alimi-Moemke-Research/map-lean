/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceReduce
public import JainChosen
public import JainTime
public import MAP.Near
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.NormNum

/-!
# Appendix C. Integer data for the residual instance

We compare four times each numerator with one and three times the
common denominator. This keeps both threshold equalities in the middle
interval. The residual point uses the original denominator, and scaling
the costs by three gives positive integers.
-/

@[expose] public section
namespace MAP.Backend.Face

open Turing.MultiTapeTM

def copies (d : ℕ) (z : ℤ) : ℤ :=
  if 4 * z < (d : ℤ) then 0 else if 4 * z ≤ 3 * (d : ℤ) then 1 else 2

/-- Scan for keys with two reserved copies and then for keys with one. -/
def reservedKeys (t : Table) (p : Point) : List ℕ × List ℕ :=
  (chosen t (p.1.map (copies p.2),2),chosen t (p.1.map (copies p.2),1))

def residualNumerator (d : ℕ) (z : ℤ) : ℤ :=
  let a := 2 * z - copies d z * (d : ℤ)
  if 0 ≤ a then a else 0

def nearPoint (p : Point) : Point := (p.1.map (residualNumerator p.2),p.2)

def nearCosts (p : Point) : Vec :=
  p.1.map fun z => if 4 * z < (p.2 : ℤ) then 2 else 1

@[fun_prop] theorem copies_polytime :
    ComputableInPolyTime (fun x : ℕ × ℤ => copies x.1 x.2)
      (encProd encNat encIntBin) encIntBin := by
  unfold copies
  fun_prop

@[fun_prop] theorem reservedKeys_polytime :
    ComputableInPolyTime (fun x : Table × Point => reservedKeys x.1 x.2)
      (encProd encTable encPoint) (encProd encNames encNames) := by
  unfold reservedKeys
  fun_prop

@[fun_prop] theorem residualNumerator_polytime :
    ComputableInPolyTime (fun x : ℕ × ℤ => residualNumerator x.1 x.2)
      (encProd encNat encIntBin) encIntBin := by
  unfold residualNumerator
  fun_prop

@[fun_prop] theorem nearPoint_polytime :
    ComputableInPolyTime nearPoint encPoint encPoint := by
  unfold nearPoint
  fun_prop

@[fun_prop] theorem nearCosts_polytime :
    ComputableInPolyTime nearCosts encPoint encVec := by
  unfold nearCosts
  fun_prop

@[simp] theorem nearPoint_length (p : Point) : (nearPoint p).1.length = p.1.length := by
  simp [nearPoint]

@[simp] theorem nearPoint_denom (p : Point) : (nearPoint p).2 = p.2 := rfl

@[simp] theorem nearCosts_length (p : Point) : (nearCosts p).length = p.1.length := by
  simp [nearCosts]

theorem nearCosts_nonneg (p : Point) : ∀ a ∈ nearCosts p, 0 ≤ a := by
  intro a ha
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
  split <;> decide

private theorem below_quarter (d : ℕ) (z : ℤ) (hd : 0 < d) :
    (z : ℝ) / d < 1 / 4 ↔ 4 * z < (d : ℤ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_lt_div_iff₀ hd' (by norm_num),one_mul,mul_comm (z : ℝ)]
  exact_mod_cast Iff.rfl

private theorem copies_eq (d : ℕ) (z : ℤ) (hd : 0 < d) :
    (copies d z : ℝ) = Near.reserve ((z : ℝ) / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h : (z : ℝ) / d ≤ 3 / 4 ↔ 4 * z ≤ 3 * (d : ℤ) := by
    rw [div_le_div_iff₀ hd' (by norm_num),mul_comm (z : ℝ)]
    exact_mod_cast Iff.rfl
  simp only [copies,Near.reserve,below_quarter d z hd,h]
  split_ifs <;> norm_num

private theorem residual_eq (d : ℕ) (z : ℤ) (hd : 0 < d) :
    (residualNumerator d z : ℝ) / d = Near.amount ((z : ℝ) / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he : residualNumerator d z = max (2 * z - copies d z * (d : ℤ)) 0 := by
    simp only [residualNumerator,max_def]
    split_ifs <;> omega
  rw [he,Int.cast_max,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_mul,
    Int.cast_natCast,Int.cast_zero,copies_eq d z hd,← max_div_div_right hd'.le,
    zero_div,sub_div,mul_div_assoc,mul_div_cancel_right₀ _ hd'.ne',Near.amount]

variable (I : Input) (h : Backend.Valid I) (p : Point)
    (hp : p.1.length = I.2.2.length) (hd : 0 < p.2) (e : Entry I.2.2)

include hp hd

private theorem mem_reserved (n : ℕ) (hn : 0 < n) :
    e ∈ Backend.selection I.2.2 (chosen I.2.2 (p.1.map (copies p.2),n)) ↔
      Near.reserve (decode I h p e) = n := by
  obtain ⟨i,rfl⟩ := (indexEquiv I.2.2 h.2).surjective e
  have hi : i.val < p.1.length := hp.symm ▸ i.isLt
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [(chosen_spec I h (p.1.map (copies p.2),n) (by simp [hp]) hn).2.2,
    JainProgress.mem_selection,decode_get,decode_get,div_eq_iff hn',one_mul]
  simp [List.getD,hi,copies_eq p.2 _ hd]

theorem reserve_decode :
    let u := reservedKeys I.2.2 p
    Near.reserve (decode I h p e) =
      (if e ∈ Backend.selection I.2.2 u.1 then 2 else 0) +
      (if e ∈ Backend.selection I.2.2 u.2 then 1 else 0) := by
  simp only [reservedKeys,mem_reserved I h p hp hd e 2 (by decide),
    mem_reserved I h p hp hd e 1 (by decide)]
  unfold Near.reserve
  split_ifs <;> omega

theorem nearPoint_decode :
    decode I h (nearPoint p) e = Near.amount (decode I h p e) := by
  obtain ⟨i,rfl⟩ := (indexEquiv I.2.2 h.2).surjective e
  have hi : i.val < p.1.length := hp.symm ▸ i.isLt
  rw [decode_get,decode_get]
  simpa [nearPoint,List.getD,hi] using residual_eq p.2 p.1[i.val] hd

theorem nearCosts_decode :
    prices I h (nearCosts p) e = 3 * Near.cost (decode I h p e) := by
  obtain ⟨i,rfl⟩ := (indexEquiv I.2.2 h.2).surjective e
  have hi : i.val < p.1.length := hp.symm ▸ i.isLt
  rw [prices,Equiv.symm_apply_apply,decode_get,Near.cost]
  simp only [below_quarter p.2 _ hd]
  simp [nearCosts,List.getD,hi]
  split <;> norm_num

end MAP.Backend.Face
