/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentBuy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Reindexing the expanded cut by destination

Each incoming g-link is paid for at its receiving triangle. The final
backbone edge and the f-links are kept separate.
-/

@[expose] public section
namespace MAP.Attachment.Expanded
open Finset

def siteBill (s : ℕ → Choice) (U : Leaves) (T : Colors) (j : ℕ) :=
  paidSite (choice s j) (fromSpine U T j) (U (j+1)) (U (j-1)) (T j)

def terminal (k : ℕ) (U : Leaves) (T : Colors) :=
  bit (fromSpine U T k) (U (k+1))

def direct (k : ℕ) (s : ℕ → Choice) (U : Leaves) (i : ℕ) :=
  if mark k s i then 0 else bit (U i) (U (i+1))

def bill (k : ℕ) (s : ℕ → Choice) (U : Leaves) (T : Colors) :=
  (∑ j ∈ range k, siteBill s U T j) + terminal k U T +
   ∑ i ∈ range (k+1), direct k s U i

theorem reindex_g (k : ℕ) (s : ℕ → Choice) (U : Leaves) (T : Colors) :
    (∑ i ∈ range k, val (buyG k s i) (U i) (target k s U T i)) =
    ∑ j ∈ range k, (if (choice s j).save then
      (bit (U (j-1)) (T j (choice s j).slot (choice s j).port) : ℝ) else 0) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [sum_range_succ]
    conv_rhs => rw [sum_range_succ']
    have h0 : ¬(choice s 0).save := by simp [choice,Choice.save]
    simp only [buyG,mark,lt_self_iff_false,ite_false,Bool.false_eq_true,
      ite_eq_right h0,val,zero_mul,add_zero]
    apply sum_congr rfl
    intro i hi
    have hl := mem_range.mp hi
    have hh : i+1 < k+1 := by omega
    simp [hh,target,choice,hl.ne,ite_mul]

theorem cut_eq (k : ℕ) (s : ℕ → Choice) (U : Leaves) (T : Colors) :
    cut k s (buyF k s) (buyG k s) star (fun j => select (s j)) U T =
    (bill k s U T : ℝ) := by
  have hf (i : ℕ) : val (buyF k s i) (U i) (U (i+1)) = (direct k s U i : ℝ) := by
    unfold val buyF direct
    split <;> simp
  have hb : (∑ i ∈ range (k+1), (bit (fromSpine U T i) (toSpine k U T i) : ℝ)) =
      (∑ i ∈ range k, (bit (fromSpine U T i) (T i 0 1) : ℝ)) + (terminal k U T : ℝ) := by
    rw [sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro i hi
      simp [toSpine,(mem_range.mp hi).ne]
    · simp [toSpine,terminal]
  simp only [cut,hf,hb,reindex_g,weight_eq,bill,Nat.cast_add,Nat.cast_sum,
    siteBill,purchased_cut,sum_add_distrib]
  ring

end MAP.Attachment.Expanded
