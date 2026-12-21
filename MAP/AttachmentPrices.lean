/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentBuy
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting each crossing of the reduced graph once

The two descriptions of a rerouted arc (as the outgoing arc from a leaf
and an incoming one at the destination) are charged at its destination.
-/

@[expose] public section
namespace MAP.Attachment.Expanded
open Finset Reduced

def extraPrice (k : ℕ) (s : ℕ → Choice) (z : ℕ → ℕ → ℕ) (i : ℕ) :=
  if mark k s i then 0 else z (u k i) (u k (i+1))

def armsPrice (k : ℕ) (s : ℕ → Choice) (z : ℕ → ℕ → ℕ) (j : ℕ) :=
  z (branch k s (j+1)) (w (j+1)) + z (w (j+1)) (u k (j+1)) +
  (if middle (choice s j) then z (u k (j-1)) (w (j+1)) else 0)

def sumPrice (k : ℕ) (s : ℕ → Choice) (z : ℕ → ℕ → ℕ) :=
  (∑ i ∈ range (k+1), z (back k s i) (v (i+1))) +
  (∑ i ∈ range (k+1), extraPrice k s z i) +
  ∑ j ∈ range k, armsPrice k s z j

variable {k : ℕ} {s : ℕ → Choice} {z : ℕ → ℕ → ℕ}

theorem sumPrice_add (k : ℕ) (s : ℕ → Choice) (x y : ℕ → ℕ → ℕ) :
    sumPrice k s (fun a b => x a b + y a b) = sumPrice k s x + sumPrice k s y := by
  have he (i : ℕ) : extraPrice k s (fun a b => x a b + y a b) i =
      extraPrice k s x i + extraPrice k s y i := by
    simp only [extraPrice]; split <;> omega
  have ha (j : ℕ) : armsPrice k s (fun a b => x a b + y a b) j =
      armsPrice k s x j + armsPrice k s y j := by
    simp only [armsPrice]; split <;> omega
  simp only [sumPrice,he,ha,sum_add_distrib]
  omega

theorem sumPrice_mono (k : ℕ) (s : ℕ → Choice) {x y : ℕ → ℕ → ℕ}
    (h : ∀ a b, x a b ≤ y a b) : sumPrice k s x ≤ sumPrice k s y := by
  unfold sumPrice
  refine Nat.add_le_add (Nat.add_le_add (sum_le_sum (fun _ _ => h _ _)) ?_) ?_
  · apply sum_le_sum; intro i _; unfold extraPrice; split <;> first | exact le_rfl | exact h _ _
  · apply sum_le_sum; intro j _; unfold armsPrice
    apply Nat.add_le_add (Nat.add_le_add (h _ _) (h _ _))
    split <;> first | exact le_rfl | exact h _ _

theorem back_paid {i : ℕ} (hi : i ≤ k) :
    z (back k s i) (v (i+1)) ≤ sumPrice k s z := by
  have h := single_le_sum (s := range (k+1)) (f := fun j => z (back k s j) (v (j+1)))
    (fun a _ => Nat.zero_le _) (mem_range.mpr (by omega : i < k+1))
  unfold sumPrice
  omega

theorem arm_paid {j : ℕ} (hj : j < k) : armsPrice k s z j ≤ sumPrice k s z := by
  have h := single_le_sum (s := range k) (f := armsPrice k s z)
    (fun a _ => Nat.zero_le _) (mem_range.mpr hj)
  unfold sumPrice
  omega

theorem mark_cases (a : Choice) (hs : a.save) (hr : ¬right a) :
    pendant a ∨ middle a := by
  rcases a with ⟨d,c⟩|⟨d,c⟩ <;> cases d <;>
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;>
    first | contradiction | decide

theorem no_right (a : Choice) (hs : ¬a.save) : ¬right a := by
  rcases a with ⟨d,c⟩|⟨d,c⟩ <;> cases d <;>
    rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;>
    first | contradiction | decide

theorem arc_paid {a b : ℕ} (h : Arc k s a b) (z : ℕ → ℕ → ℕ) :
    z a b ≤ sumPrice k s z := by
  cases h with
  | spine i hi => exact back_paid hi
  | upper i hi hk =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact le_trans (Nat.le_add_right ..) (le_trans (Nat.le_add_right ..) (arm_paid hk))
  | lower i hi hk =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    exact le_trans (Nat.le_add_left ..) (le_trans (Nat.le_add_right ..) (arm_paid hk))
  | extra i hi =>
    have hm : mark k s i = (site k s (i+2)).save := by
      by_cases h : i+1<k
      · simp [mark,h,site,show i+2 ≤ k by omega]
      · simp [mark,h,site,show ¬i+2 ≤ k by omega,Choice.save]
    by_cases h : mark k s i
    · have h' : (site k s (i+2)).save := hm ▸ h
      have hh : i+1<k := by by_contra hn; simp [mark,hn] at h
      by_cases hr : right (site k s (i+2))
      · have hb := back_paid (s := s) (z := z) (i := i+2) hh
        simpa [back,head,hr] using hb
      have ha := arm_paid (s := s) (z := z) hh
      simp only [armsPrice,show i+1+1=i+2 by rfl] at ha
      rw [head,ite_eq_right hr,ite_eq_left h']
      rcases mark_cases _ h' hr with hp | hp
      · simp only [branch,ite_eq_left hp,Nat.add_sub_cancel] at ha
        omega
      · have he : choice s (i+1) = site k s (i+2) := by
          simp [site,choice,show i+2 ≤ k by omega]
        simp only [he,ite_eq_left hp,Nat.add_sub_cancel] at ha
        omega
    · have hh : ¬ (site k s (i+2)).save := by rwa [← hm]
      rw [head,ite_eq_right (no_right _ hh),ite_eq_right hh]
      have he := single_le_sum (s := range (k+1)) (f := extraPrice k s z)
        (fun a _ => Nat.zero_le _) (mem_range.mpr (by omega : i < k+1))
      rw [extraPrice,ite_eq_right h] at he
      unfold sumPrice
      omega

def toll (S : ℕ → Bool) (a b : ℕ) := bit (S a) (S b)

theorem two_paid (hk : 2 ≤ k) (s : ℕ → Choice) (S : ℕ → Bool)
    (hn : ∃ i ≤ 3*k+1, S i ≠ S 0) : 2 ≤ sumPrice k s (toll S) := by
  obtain ⟨a,b,c,d,h1,h2,ha,hb,hd⟩ := two_crossings hk s S hn
  let ticket (i j p q : ℕ) : ℕ := if p=i ∧ q=j then 1 else 0
  have h := arc_paid h1 (ticket a b)
  have g := arc_paid h2 (ticket c d)
  have hm := sumPrice_mono k s (x := fun p q => ticket a b p q + ticket c d p q)
    (y := toll S) (by
      intro p q
      unfold ticket toll bit
      split <;> split <;> split <;> grind)
  rw [sumPrice_add] at hm
  rw [show ticket a b a b = 1 by simp [ticket]] at h
  rw [show ticket c d c d = 1 by simp [ticket]] at g
  omega

end MAP.Attachment.Expanded
