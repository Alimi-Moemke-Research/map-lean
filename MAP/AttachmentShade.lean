/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentPrices
public import MAP.AttachmentBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Projecting a cut of the purchased graph

We assign a color to every rank of the reduced graph, cutting the spine
arcs into two parts at each right corner. The price bound retains the
two parts separately, so a change of color at an otherwise invisible
right corner still costs two.
-/

@[expose] public section
namespace MAP.Attachment.Expanded
open Finset Reduced

def shade (k : ℕ) (s : ℕ → Choice) (U : Leaves) (T : Colors) (i : ℕ) : Bool :=
  if i = 3*k+1 then U (k+1)
  else if i%3 = 0 then U (i/3)
  else if i%3 = 1 then center (choice s (i/3)) (T (i/3))
  else joint (choice s (i/3)) (U (i/3+1)) (T (i/3))

variable {k j : ℕ} (s : ℕ → Choice) (U : Leaves) (T : Colors)

theorem shade_zero (k : ℕ) : shade k s U T 0 = U 0 := by
  simp [shade]

theorem shade_u (hj : j ≤ k+1) : shade k s U T (u k j) = U j := by
  by_cases h : j = k+1
  · simp [shade,u,h]
  simp [shade,u,min_eq_left (show 3*j ≤ 3*k+1 by omega),
    show 3*j ≠ 3*k+1 by omega]

theorem shade_end (k : ℕ) : shade k s U T (v (k+1)) = U (k+1) := by
  simp [shade,show v (k+1) = 3*k+1 by unfold v; omega]

theorem shade_v (hj : j < k) : shade k s U T (v (j+1)) = center (choice s j) (T j) := by
  simp only [shade,ite_eq_right (show v (j+1) ≠ 3*k+1 by unfold v; omega),
    show v (j+1) % 3 = 1 by unfold v; omega,show v (j+1) / 3 = j by unfold v; omega]
  rfl

theorem shade_w (_hj : j < k) :
    shade k s U T (w (j+1)) = joint (choice s j) (U (j+1)) (T j) := by
  simp only [shade,ite_eq_right (show w (j+1) ≠ 3*k+1 by unfold w; omega),
    show w (j+1) % 3 = 2 by unfold w; omega,show w (j+1) / 3 = j by unfold w; omega]
  rfl

theorem shade_back (hj : j < k) :
    shade k s U T (back k s (j+1)) =
      out (choice s j) (center (choice s j) (T j)) (U (j-1)) := by
  have he : right (site k s (j+1)) = right (choice s j) := by
    by_cases h : j = 0
    · subst j; rfl
    simp [site,choice,h,show 2 ≤ j+1 by omega,show j+1 ≤ k by omega]
  unfold back out
  rw [he]
  split
  · rw [show j+1-2 = j-1 by omega,shade_u s U T (by omega)]
  · exact shade_v s U T hj

theorem shade_branch (hj : j < k) :
    shade k s U T (branch k s (j+1)) =
      down (choice s j) (center (choice s j) (T j)) (U (j-1)) := by
  have he : pendant (site k s (j+1)) = pendant (choice s j) := by
    by_cases h : j = 0
    · subst j; rfl
    simp [site,choice,h,show 2 ≤ j+1 by omega,show j+1 ≤ k by omega]
  unfold branch down
  rw [he]
  split
  · rw [show j+1-2 = j-1 by omega,shade_u s U T (by omega)]
  · exact shade_v s U T hj

def inlet (s : ℕ → Choice) (U : Leaves) (T : Colors) (n : ℕ) (i : ℕ) := bit (fromSpine U T i) (shade n s U T (v (i+1)))
def outlet (s : ℕ → Choice) (U : Leaves) (T : Colors) (n : ℕ) (i : ℕ) := bit (shade n s U T (back n s (i+1))) (T i 0 2)

theorem site_price (hj : j < k) :
    inlet s U T k j + outlet s U T k j + armsPrice k s (toll (shade k s U T)) j ≤
     siteBill s U T j := by
  have h := spine_bound (choice s j) (fromSpine U T j) (U (j+1)) (U (j-1)) (T j)
  simp only [inlet,outlet,armsPrice,toll,shade_v s U T hj,shade_w s U T hj,
    shade_back s U T hj,shade_branch s U T hj,
    shade_u s U T (show j+1 ≤ k+1 by omega),shade_u s U T (show j-1 ≤ k+1 by omega),
    siteBill,← Nat.add_assoc]
  exact h


theorem price_bound (k : ℕ) :
    (∑ i ∈ range (k+1), inlet s U T k i) +
    (∑ j ∈ range k, outlet s U T k j) +
    (∑ j ∈ range k, armsPrice k s (toll (shade k s U T)) j) +
    (∑ i ∈ range (k+1), direct k s U i) ≤ bill k s U T := by
  have h := sum_le_sum (s := range k)
    (fun j hj => site_price s U T (mem_range.mp hj))
  rw [sum_add_distrib,sum_add_distrib] at h
  have he : inlet s U T k k = terminal k U T := by
    simp [inlet,shade_end,terminal]
  rw [sum_range_succ,he,bill]
  omega

theorem reduced_price (k : ℕ) : sumPrice k s (toll (shade k s U T)) ≤ bill k s U T := by
  let z := toll (shade k s U T)
  let pad (i : ℕ) := if i=0 then 0 else outlet s U T k (i-1)
  have he (i : ℕ) : z (back k s i) (v (i+1)) ≤ inlet s U T k i + pad i := by
    cases i with
    | zero =>
      have h : back k s 0 = 0 := rfl
      simp [z,toll,h,shade_zero,inlet,fromSpine,pad]
    | succ i =>
      simp only [inlet,pad,fromSpine,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      rw [Nat.add_comm (bit _ _) (outlet _ _ _ _ _)]
      exact bit_tri _ _ _
  have hx (i : ℕ) (hi : i ∈ range (k+1)) : extraPrice k s z i = direct k s U i := by
    have := mem_range.mp hi
    simp only [extraPrice,direct,z,toll,shade_u s U T (show i ≤ k+1 by omega),
      shade_u s U T (show i+1 ≤ k+1 by omega)]
  have hp : (∑ i ∈ range (k+1), pad i) = ∑ j ∈ range k, outlet s U T k j := by
    rw [sum_range_succ']
    simp [pad]
  have h := sum_le_sum (s := range (k+1)) (fun i _ => he i)
  rw [sum_add_distrib,hp] at h
  have hh := price_bound s U T k
  change sumPrice k s z ≤ _
  rw [sumPrice,sum_congr rfl hx]
  dsimp only [z] at *
  rw [Nat.add_right_comm]
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right h _) _) hh

end MAP.Attachment.Expanded
