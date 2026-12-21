/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SavingPlan
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A cycle purchase with a prescribed heavy link

The separator computation identifies a confined shore. We maximize the
numerator over the crossing paid labels. After prescribing the corresponding
edge we can use any perfect matching off the root. The alternating component
through the exit necessarily contains the separator vertex that pays for it.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Endpoint MAP.Matching MAP.Flexibility MAP.Separator
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Multigraph Cslib.WeightedCut Turing.MultiTapeTM WCut

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000

theorem action_spec (I : Input) (A : List ℕ) (w : Weights) (d : ℕ) (a : ℝ)
    (h : Valid I) (hi : (network I h).IsInstance)
    (ha : (decodeBlocks I A h).Nonempty)
    (hx : (network I h).CutBounds (value w d))
    (hn : ¬ IsFactorCritical (graph (network I h) (decodeBlocks I A h) hi.2.1
      (rowOrientation I h hi.2.1) ∅)) :
    let G := network I h
    let B := decodeBlocks I A h
    let C := decodeBlocks I (action I A w).1 h
    let P := selection I.2.2 (action I A w).2
    let hm := hi.2.1
    let o := rowOrientation I h hm
    let x := value (t := I.2.2) w d
    ∃ j : Entry I.2.1, Sum.inl j ∈ C ∧ Disjoint B C ∧ G.GoodOn hm C P ∅ ∧ P.card ≤ C.card ∧
      remaining G B hm o x {j} + 2 ≤ remaining G B hm o x ∅ ∧
      (∑ e : Contraction.Live G.paid (G.merge hm C), x e.val) + 2 * a +
        a ^ 2 * (candidates G B hm o x {j}).card ≤
      (∑ e, x e) + a ^ 2 * (candidates G B hm o x ∅).card := by
  let G := network I h
  let B := decodeBlocks I A h
  let hm := hi.2.1
  let o := rowOrientation I h hm
  let x := value (t := I.2.2) w d
  have h0 : ∀ e, 0 ≤ x e := value_nonneg w d
  obtain ⟨D,F,hch,K,hK,hks,b,hb,u,hu,hbu,j,hj,gain⟩ :=
    chooseShore_spec I A h hm ha hi.2.2 hn
  obtain ⟨f,hf,s,hs,hcount⟩ := heavy_boundary G B hm o ha h0 hx hch hK gain
  obtain ⟨e,he,hmax,v,z,he',hv,hz,heq⟩ :=
    heavyExit_spec I A w (chooseShore I A) h hm hks ⟨f,hf⟩
  have hs : 1 ≤ (s : ℝ) * x e :=
    hs.trans (mul_le_mul_of_nonneg_left (value_mono w d (hmax f hf)) (Nat.cast_nonneg _))
  let π := project G B hm o
  change π v ∉ K at hv
  change π z ∈ K at hz
  have hadj : (graph G B hm o ∅).Adj (π v) (π z) := by
    apply project_paid G B hm o ∅
    exact toSimpleGraph_adj.mpr ⟨fun h => hv (h.symm ▸ hz),e,
      by rw [Function.comp_apply,he',Sym2.map_mk]⟩
  have hw := confined_exits K hK _ hz _ hadj.symm hv
  have hM := matching_ok G B hm o ∅
  have hone := matching_card G B
  have hr := matching_misses_root G B
  have hP := hch.prescribed_exists hM hone hr hK hb hu hbu hz hv hadj
  obtain ⟨T,N,hT,hN,hwT,hnT,hcl,hmat,hcov,hnew,hconn⟩ :=
    prescribed_spec I A h hm (π v) (π z) hP
  have hbT := hch.old_exit hM hone hr hK hb hw hu hz hbu hwT hnT hcl hmat hcov hnew
  let Z := prescribed I A (pointName I A h (π v),pointName I A h (π z))
  obtain ⟨hjC,hd,hvC,hwC,hgood,hpaid⟩ :=
    buyCycle_spec I A Z h hm hT hN hbT hj hnT hcl hmat hcov hnew hconn he' rfl rfl
  let C := decodeBlocks I (buyCycle I A Z).1 h
  have hact : action I A w = buyCycle I A Z := by
    exact congrArg (fun r => buyCycle I A (prescribed I A r)) heq
  rw [hact]
  refine ⟨j,hjC,hd,hgood,hpaid,remaining_drop G B hm o hi.1 ha h0 hx hch gain,?_⟩
  exact saving_step_cost G B hm o x a h0 (C := C) he' hvC hwC hs hcount

end MAP.Backend.Saving
