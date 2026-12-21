/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentGraphShore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Counting the free labels of a shore

One free edge joins every pendant leaf to its branch. Each retained
pair of arm triangles supplies exactly three further free edges.
-/

@[expose] public section
namespace MAP.Attachment.Graph

open Expanded Finset Cslib.Multigraph

variable {k : ℕ} {s : ℕ → Choice} (U : Leaves) (T : Colors)

noncomputable def fee : Free k s → ℝ :=
  contribution free (fun _ => 1) U T

theorem fee_path (i : Fin (k+1)) :
    fee U T (s := s) (.inl i) = (bit (fromSpine U T i) (toSpine k U T i) : ℝ) := by
  unfold fee
  rw [crossing _ _ _ _ _ (free.eq_1 i),Expanded.val,one_mul,left,right,fromSpine,toSpine]
  split <;> split <;> rfl

theorem fee_pendant (i : Fin k) :
    fee U T (s := s) (.inr (.inl i)) =
    (if (choice s i.val).drop then (bit (U (i.val+1)) (T i 0 0) : ℝ)
      else (bit (U (i.val+1)) (T i 1 0) : ℝ)) := by
  unfold fee
  rw [crossing _ _ _ _ _ (free.eq_2 i),Expanded.val,one_mul,lower]
  split <;> rfl

noncomputable def extra (j : ℕ) : ℝ :=
  (bit (T j 2 0) (T j 0 0) : ℝ) + bit (T j 1 1) (T j 2 1) + bit (T j 1 2) (T j 2 2)

theorem fee_arm (i : Arms k s) :
    (∑ c : Fin 3, fee U T (.inr (.inr (i,c)))) = extra T i.val := by
  have hc (c : Fin 3) : fee U T (.inr (.inr (i,c))) =
      (bit (T i.val 2 c) (paint U T (upper i c)) : ℝ) := by
    unfold fee
    rw [crossing _ _ _ _ _ (free.eq_3 i c),Expanded.val,one_mul]
    rfl
  rw [Fin.sum_univ_three,hc,hc,hc]
  unfold extra
  rw [bit_symm (T i.val 1 1) (T i.val 2 1),bit_symm (T i.val 1 2) (T i.val 2 2)]
  rfl

theorem fee_arms :
    (∑ p : Arms k s × Fin 3, fee U T (.inr (.inr p))) =
    ∑ i : Fin k, if ¬(choice s i.val).drop then extra T i else 0 := by
  rw [Fintype.sum_prod_type,← sum_filter]
  simp only [fee_arm]
  symm
  exact sum_subtype _ (fun t => by simp) (fun t : Fin k => extra T t.val)

theorem free_cut :
    ((edgeCut free (shore k s U T)).card : ℝ) =
    (∑ i ∈ range (k+1), (bit (fromSpine U T i) (toSpine k U T i) : ℝ)) +
    (∑ j ∈ range k, (branchFree (choice s j) (U (j+1)) (T j) : ℝ)) := by
  have he := crossing_sum (free (k := k) (s := s)) (fun _ => (1 : ℝ)) U T
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [he]
  change (∑ e : Free k s, fee U T e) = _
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,fee_arms,← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range,← sum_add_distrib]
  simp only [fee_path,fee_pendant]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro i _
  by_cases h : (choice s i.val).drop <;> simp [h,branchFree,extra]
  ring

end MAP.Attachment.Graph
