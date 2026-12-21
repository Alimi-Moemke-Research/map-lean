/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentLifting
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Purchases on the expanded graph

The binary vector pays for a single f or g at each index. Each triangle
has the two edges meeting port zero, except the receiving triangle at
a saving site, where only the edge opposite the incoming link is bought.
-/

@[expose] public section
namespace MAP.Attachment.Expanded
open Finset MAP.Lower Reduced

def mark (k : ℕ) (s : ℕ → Choice) (i : ℕ) : Bool :=
  if i+1 < k then (s (i+1)).save else false

noncomputable def buyF (k : ℕ) (s : ℕ → Choice) (i : ℕ) : ℝ :=
  if mark k s i then 0 else 1
noncomputable def buyG (k : ℕ) (s : ℕ → Choice) (i : ℕ) : ℝ :=
  if mark k s i then 1 else 0
noncomputable def star (c : Fin 3) : ℝ := if c = 0 then 0 else 1
noncomputable def select (a : Choice) (t c : Fin 3) : ℝ :=
  if a.save && t == a.slot then if c = a.port then 1 else 0 else star c

theorem binary (k : ℕ) (s : ℕ → Choice) :
    (∀ i, buyF k s i = 0 ∨ buyF k s i = 1) ∧
    (∀ i, buyG k s i = 0 ∨ buyG k s i = 1) ∧
    (∀ c, star c = 0 ∨ star c = 1) ∧
    (∀ j t c, select (s j) t c = 0 ∨ select (s j) t c = 1) := by
  refine ⟨fun i => ?_,fun i => ?_,fun c => ?_,fun j t c => ?_⟩ <;>
    simp only [buyF,buyG,select,star] <;> split_ifs <;> simp

theorem star_sum : ∑ c, star c = 2 := by norm_num [Fin.sum_univ_three,star]

theorem selected_count (a : Choice) :
    siteCost a (select a) = (siteCount a : ℝ) := by
  unfold siteCost siteCount
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro t _
  split
  next ht =>
    by_cases h : (a.save && t == a.slot)
    · simp [select,h]
    · simp only [ite_eq_right h,select,star_sum,Nat.cast_ofNat]
  next _ => simp

theorem cost_eq (k : ℕ) (s : ℕ → Choice) :
    total k s (buyF k s) (buyG k s) star (fun j => select (s j)) = count k s := by
  have he (i : ℕ) : buyF k s i + buyG k s i = 1 := by
    unfold buyF buyG
    split <;> simp
  simp [total,caterpillarCost,he,star_sum,selected_count,count]

theorem weight_eq (s : ℕ → Choice) (j : ℕ) :
    weights star (fun i => select (s i)) j = select (choice s j) := by
  by_cases h : j=0
  · subst j
    funext t c
    simp [weights,choice,select,Choice.save]
  · simp [weights,choice,h]

set_option maxHeartbeats 1300000 in
/-- Accounting for all purchased edges within one site, the incoming
backbone edge, and the incoming g-link if it was selected. -/
theorem purchased_cut (a : Choice) (l u g : Bool) (t : Color) :
    (paidSite a l u g t : ℝ) =
    (bit l (t 0 1) : ℝ) + branchFree a u t + inside a (select a) t +
      (if a.save then (bit g (t a.slot a.port) : ℝ) else 0) := by
  have hb (x : Panel) :
      ∑ c : Fin 3, val (star c) (x (c+1)) (x (c+2)) =
        (bit (x 1) (x 0) : ℝ) + bit (x 2) (x 0) := by
    rw [Fin.sum_univ_three]
    change val 0 (x 1) (x 2) + val 1 (x 2) (x 0) + val 1 (x 0) (x 1) = _
    simp [val,bit_symm (x 0) (x 1),add_comm]
  have hr (x : Panel) (r : Fin 3) :
      ∑ c : Fin 3, val (if c=r then 1 else 0) (x (c+1)) (x (c+2)) =
        (bit (x (r+1)) (x (r+2)) : ℝ) := by simp [val,ite_mul]
  have hn (i : Fin 3) :
      (∑ c : Fin 3, val (select a i c) (t i (c+1)) (t i (c+2))) =
      if a.save && i == a.slot then (bit (t i (a.port+1)) (t i (a.port+2)) : ℝ)
      else (bit (t i 1) (t i 0) : ℝ) + bit (t i 2) (t i 0) := by
    unfold select
    split
    · exact hr _ _
    · exact hb _
  unfold inside
  rw [Fin.sum_univ_three,hn,hn,hn]
  have h1 : (1+1 : Fin 3) = 2 := rfl
  have h2 : (1+2 : Fin 3) = 0 := rfl
  have h3 : (2+1 : Fin 3) = 0 := rfl
  have h4 : (2+2 : Fin 3) = 1 := rfl
  rcases a with ⟨d,c⟩|⟨d,c⟩ <;> cases d <;>
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;>
    simp [paidSite,spineBuy,arm,fullArm,armBuy,Choice.present,Choice.save,Choice.port,
      Choice.slot,Choice.drop,branchFree,midA,midB,right,Reduced.pendant,h1,h2,h3,h4,
      bit_symm (t 0 0) (t 0 1),bit_symm (t 1 0) (t 1 1),bit_symm (t 2 0) (t 2 1),
      bit_symm (t 1 0) (t 1 2),bit_symm (t 2 0) (t 2 2)] <;> ring

end MAP.Attachment.Expanded
