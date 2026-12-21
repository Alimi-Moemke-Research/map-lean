/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SavingStep
public import MAP.MergeExposure
public import MAP.MergeLift
public import MAP.MergeUnused
public import MAP.CriticalCost
import Mathlib.Tactic.Linarith

/-!
# Recursion for the saving in Theorem B.1

The induction uses a common parameter a. At each purchase the eligible
degree slack falls by at least two, and the loss of LP mass together with
the decrease in the label term pays for the other 2a units. The number of
vertices decreases even when the cycle is parallel to a single free edge.
-/

@[expose] public section
namespace MAP.Saving

open Finset MAP.Endpoint Cslib.Combinatorics.HamiltonianAndGallai

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1400000

theorem recurse (a : ℝ) (ha : a ≤ 1) (n : ℕ)
    {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E)
    (hi : G.IsInstance) (r : V) (o : Orientation G) (x : E → ℝ)
    (h0 : ∀ e, 0 ≤ x e) (hx : G.CutBounds x) (hV : Fintype.card V ≤ n) :
    ∃ Q, G.Feasible Q ∧
      2 * (Q.card : ℝ) ≤ 2 * (Fintype.card G.Block : ℝ) + (∑ e, x e) +
        (1 - a) * remaining G {G.blockOf hi.2.1 r} hi.2.1 o x ∅ +
        a ^ 2 * (candidates G {G.blockOf hi.2.1 r} hi.2.1 o x ∅).card := by
  induction n generalizing V F E with
  | zero =>
    have := hi.1
    omega
  | succ n ih =>
    let hm := hi.2.1
    let A : Finset G.Block := {G.blockOf hm r}
    have ha' := sub_nonneg.mpr ha
    by_cases hc : IsFactorCritical (graph G A hm o ∅)
    · obtain ⟨Q,hf,hq⟩ := G.critical_cost hi (G.blockOf hm r) o hc h0 hx
      refine ⟨Q,hf,?_⟩
      exact (hq.trans (le_add_of_nonneg_right
        (mul_nonneg ha' (remaining_nonneg G A hm o hi.1 hx)))).trans
        (le_add_of_nonneg_right (mul_nonneg (sq_nonneg a) (Nat.cast_nonneg _)))
    obtain ⟨j,C,P,hj,hd,hgood,hpaid,hslack,hsaving⟩ :=
      saving_step G A hm o x a hi (singleton_nonempty _) h0 hx hc
    let q := G.merge hm C
    let H := G.contract q
    let hm' := G.merge_free hm C
    let A' : Finset H.Block := {H.blockOf hm' (q r)}
    have hr : G.blockOf hm r ∉ C := disjoint_left.mp hd (mem_singleton_self _)
    have hne : C.Nonempty := ⟨_,hj⟩
    have hi' := G.merge_instance hm C hi hne hr
    have ht := G.merge_card_lt hm C hj
    have hV' := Nat.le_of_lt_succ (lt_of_lt_of_le ht hV)
    obtain ⟨o',hp⟩ := merge_exposure G hm C o r hj hr
    obtain ⟨he,hc'⟩ := merge_unused G hm C A o x hm' A' o' {j} ∅ hi.1 hx hp
    obtain ⟨Q',hf',hcost⟩ := ih H hi' (q r) o' (fun e => x e.val)
      (fun e => h0 e.val) (G.cutBounds_contract q (G.merge_surjective hm C hne) hx) hV'
    obtain ⟨Q,hf,hq⟩ := G.merge_lift hm C hgood hf'
    refine ⟨Q,hf,?_⟩
    have hcount : (Q.card : ℝ) + Fintype.card H.Block ≤
        (Q'.card : ℝ) + Fintype.card G.Block + 1 := by
      have hb : Fintype.card H.Block + C.card = Fintype.card G.Block + 1 :=
        G.merge_block_card hm C
      exact_mod_cast (show Q.card + Fintype.card H.Block ≤ Q'.card + Fintype.card G.Block + 1
        by omega)
    have hcharge := mul_le_mul_of_nonneg_left ((add_le_add_left he 2).trans hslack) ha'
    have hcan := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hc') (sq_nonneg a)
    linarith only [hcount,hcost,hcharge,hcan,hsaving]

end MAP.Saving
