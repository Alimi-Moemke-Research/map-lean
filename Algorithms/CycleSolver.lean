/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CycleLoop
public import CycleBackend
public import MAP.FirstPaymentTough
public import MAP.CommonLink
public import MAP.Elementary
public import MAP.Tough
import Mathlib.Tactic.Linarith

/-!
# Appendix A. Trying each paid row as the first link

Every paid label gives a candidate. When all vertices are matched,
the block count is even and the LP excess is less than one, at least
one trial has a valid first cycle and saves a whole link. The final
feasibility test permits arbitrary outputs from the other trials.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Endpoint MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

set_option synthInstance.maxSize 1024

variable (I : Input)

def atLink (e : Row) := finishCycle I (cycleBlocks I e,cycleKeys I e)

def cycleSolutions : List (List ℕ) := I.2.2.map (atLink I)

set_option maxHeartbeats 1400000 in
@[fun_prop] theorem atLink_polytime :
    ComputableInPolyTime (fun x : Input × Row => atLink x.1 x.2)
      (encProd encInput encRow) encNames :=
  finishCycle_polytime.comp (g := fun x : Input × Row =>
    (x.1,cycleBlocks x.1 x.2,cycleKeys x.1 x.2)) ((ComputableInPolyTime.fst encInput encRow).prod
    (cycleBlocks_polytime.prod cycleKeys_polytime))

@[fun_prop] theorem cycleSolutions_polytime :
    ComputableInPolyTime cycleSolutions encInput (encList encNames) := by
  unfold cycleSolutions
  fun_prop

variable (h : Valid I) (hi : (network I h).IsInstance)

include hi in
theorem cycleSolutions_spec (x : Entry I.2.2 → ℝ) (hx : (network I h).LPFeasible x)
    (hfull : ∀ v, ∃ f, v ∈ (network I h).free f)
    (heven : Even (Fintype.card (network I h).Block))
    (hsmall : (∑ e, x e) < (Fintype.card (network I h).Block : ℝ) + 1) :
    ∃ y ∈ cycleSolutions I, (network I h).Feasible (selection I.2.2 y) ∧
      2 * (selection I.2.2 y).card + 2 ≤ 3 * Fintype.card (network I h).Block := by
  let G := network I h
  have hn : (Fintype.card G.Block : ℝ) + Fintype.card (Entry I.2.1) = Fintype.card (Vtx I) := by
    exact_mod_cast G.card_block_add_free hi.2.1
  have hsmall' : (∑ e, x e) < (Fintype.card (Vtx I) : ℝ) - Fintype.card (Entry I.2.1) + 1 := by
    rw [← hn,add_sub_cancel_right]
    exact hsmall
  have tq := G.blockGraph_tough hi.2.1 hx hsmall'
  have tg := G.fullGraph_tough hx hsmall'
  have cq := G.blockGraph_connected hi.2.1 hi
  have cg := G.fullGraph_connected hi.1 hx
  have hm := Network.fullGraph_matchable hi.2.1 hfull
  have hev : Even (Fintype.card (Vtx I)) := by
    obtain ⟨M,hM,hc⟩ := hm
    exact ⟨M.card,by rw [← two_mul,← matchedFinset_card_eq_two_mul hM,hc,card_univ]⟩
  obtain ⟨e,u,v,he,hne,ha,hb⟩ := G.common_link hi.2.1
    (tg.allowed_connected cg hev) cq (tq.perfect cq heven)
  let a := paidLeft I h e
  let b := paidRight I h e
  let r := G.blockOf hi.2.1 a
  let t := G.blockOf hi.2.1 b
  have oriented : r ≠ t ∧ Allowed G.fullGraph a b ∧ Allowed (G.blockGraph hi.2.1) r t := by
    change s(a,b) = s(u,v) at he
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hne,ha,hb⟩
    exact ⟨hne.symm,(show (allowedGraph G.fullGraph).Adj b a from ha).symm,
      (show (allowedGraph (G.blockGraph hi.2.1)).Adj t r from hb).symm⟩
  obtain ⟨M,hM,hcov,hm'⟩ := (tq.allowed_iff cq heven).mp oriented.2.2
  obtain ⟨hp,hs,hr,ht,_⟩ := cycle_start I h hi.2.1 e hfull oriented.1
    ((fullInput_allowed I h a b).mpr oriented.2.1) hm
  let A := decodeBlocks I (cycleBlocks I e.val) h
  obtain ⟨T,_,hc,_,cost⟩ := prepare_bound G A (rowOrientation I h hi.2.1) ⟨r,hr⟩ hi
  have hzero : T = ∅ := by
    have hc' : (T.card : ℝ) < 1 := by linarith only [cost x hx,hsmall]
    have ht' : T.card < 1 := by exact_mod_cast hc'
    exact card_eq_zero.mp (by omega)
  rw [hzero] at hc
  refine ⟨atLink I e.val,List.mem_map.mpr ⟨_,e.property,rfl⟩,?_⟩
  exact finishCycle_spec I h hi r (Twins.double_critical tq cq heven r)
    (cycleBlocks I e.val,cycleKeys I e.val) hM hcov hm' hr ht hc hp hs

end MAP.Backend
