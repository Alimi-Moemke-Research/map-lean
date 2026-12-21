/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SavingPurchase
public import SavingLoop
public import SavingTransfer
import Mathlib.Tactic.Linarith

/-!
# The cost of the executable contraction loop

All calls keep the same weight table and denominator. For the analysis
the same real parameter is used at every level. The parameter does not
enter the algorithm.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Endpoint Cslib.Combinatorics.HamiltonianAndGallai WCut

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1300000

theorem loop_spec (w : Weights) (d : ℕ) (a : ℝ) (ha : a ≤ 1) (n : ℕ)
    (I : Input) (h : Valid I) (hi : (network I h).IsInstance)
    (r : (network I h).Block) (hx : (network I h).CutBounds (value w d))
    (hV : Fintype.card (Vtx I) ≤ n) :
    let G := network I h
    let x := value (t := I.2.2) w d
    let o := rowOrientation I h hi.2.1
    let Q := selection I.2.2 (loop (w,(representative I h r).val) I n)
    G.Feasible Q ∧
      2 * (Q.card : ℝ) ≤ 2 * (Fintype.card G.Block : ℝ) + (∑ e, x e) +
        (1 - a) * remaining G {r} hi.2.1 o x ∅ +
        a ^ 2 * (candidates G {r} hi.2.1 o x ∅).card := by
  induction n generalizing I with
  | zero =>
    have := hi.1
    omega
  | succ n ih =>
    let G := network I h
    let x := value (t := I.2.2) w d
    let hm := hi.2.1
    let o := rowOrientation I h hm
    let root := (representative I h r).val
    let b : Data := (w,root)
    have ha' := sub_nonneg.mpr ha
    by_cases hc : done I root = true
    · rw [loop_done b I _ hc]
      obtain ⟨hf,hq⟩ := terminal_spec I h hi r x (value_nonneg w d) hx
        ((done_iff I h hm r).mp hc)
      exact ⟨hf,(hq.trans (le_add_of_nonneg_right
        (mul_nonneg ha' (remaining_nonneg G {r} hm o hi.1 hx)))).trans
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg a) (Nat.cast_nonneg _)))⟩
    let z := action I [root] w
    let C := decodeBlocks I z.1 h
    let P := listedKeys I.2.2 z.2
    let J := collapse I z.1
    let hJ := collapse_valid I h z.1
    have hr : decodeBlocks I [root] h = {r} := decodeBlocks_singleton I h hm r
    have hn : ¬ IsFactorCritical (graph G (decodeBlocks I [root] h) hm o ∅) := by
      rw [hr]
      exact mt (done_iff I h hm r).mpr hc
    have hs := action_spec I [root] w d a h hi (by rw [hr]; exact singleton_nonempty _) hx hn
    dsimp only at hs
    rw [hr] at hs
    obtain ⟨j,hj,hdis,hgood,hpaid,hslack,hsaving⟩ := hs
    have hr' : r ∉ C := disjoint_left.mp hdis (mem_singleton_self _)
    have hne : C.Nonempty := ⟨_,hj⟩
    obtain ⟨hi',r',hroot,hx',hsum,he,hc'⟩ := transfer I h hi r z.1 w d hx hj hr'
    have hV' := Nat.le_of_lt_succ (lt_of_lt_of_le (collapse_card_lt I h hm z.1 hj) hV)
    have H := ih J hJ hi' r' hx' hV'
    rw [hroot] at H
    obtain ⟨hf',hcost⟩ := H
    have hg : G.GoodOn hm C (selection I.2.2 P) ∅ := by
      rw [show selection I.2.2 P = selection I.2.2 z.2 from selection_listedKeys _ _]
      exact hgood
    obtain ⟨hf,hq⟩ :=
      collapse_lift I h hm z.1 hne P (loop b J n) hg (loop_sub ..) hf'
    rw [loop_next b I n hc]
    refine ⟨hf,?_⟩
    have hb : Fintype.card (network J hJ).Block + C.card = Fintype.card G.Block + 1 :=
      collapse_block_card I h hm z.1 hne
    have hpaid' : (selection I.2.2 P).card ≤ C.card := by
      rw [show selection I.2.2 P = selection I.2.2 z.2 from selection_listedKeys _ _]
      exact hpaid
    have hcount : ((selection I.2.2 (P ++ loop b J n)).card : ℝ) +
        Fintype.card (network J hJ).Block ≤
        ((selection J.2.2 (loop b J n)).card : ℝ) + Fintype.card G.Block + 1 := by
      have hh := Nat.add_le_add_right (hq.trans (Nat.add_le_add_right hpaid' _))
        (Fintype.card (network J hJ).Block)
      exact_mod_cast (show (selection I.2.2 (P ++ loop b J n)).card +
        Fintype.card (network J hJ).Block ≤
        (selection J.2.2 (loop b J n)).card + Fintype.card G.Block + 1 by
          refine hh.trans ?_
          change C.card + (selection J.2.2 (loop b J n)).card + _ ≤ _
          omega)
    have hcharge := mul_le_mul_of_nonneg_left ((add_le_add_left he 2).trans hslack) ha'
    have hcan := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hc') (sq_nonneg a)
    dsimp only [b,J,hJ,G,x,o,hm,P,z,root] at hcount hcost hcharge hcan hsaving hsum ⊢
    linarith only [hcount,hcost,hcharge,hcan,hsaving,hsum]

end MAP.Backend.Saving
