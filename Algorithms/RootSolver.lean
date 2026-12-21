/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Solver
public import MAP.Restart
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Trying every initial root

The candidates use only the two input tables. For a fixed feasible LP
vector, an unmatched root or a restart at a charged pair saves a repair
in the budget. A run requiring no flags leaves just the case of an even
number of genuine pairs and less than one unit of excess.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Endpoint MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

set_option synthInstance.maxSize 512

/-- Run the augmentation algorithm with a specified initial block key. -/
def atRoot (I : Input) (root : ℕ) : List ℕ :=
  let flags := endpointFlags I [root]
  repairAll I (purchases pickEar I flags root) flags root

/-- Try every block representative, with no LP vector as input. -/
def rootSolutions (I : Input) : List (List ℕ) :=
  (blockGraph I).vertices.map (atRoot I)

@[fun_prop] theorem atRoot_polytime :
    ComputableInPolyTime (fun x : Input × ℕ => atRoot x.1 x.2)
      (encProd encInput encNat) encNames := by
  have hp := ComputableInPolyTime.fst encInput encNat
  have hr := ComputableInPolyTime.snd encInput encNat
  have hf : ComputableInPolyTime (fun x : Input × ℕ => endpointFlags x.1 [x.2])
      (encProd encInput encNat) encNames := by fun_prop
  have hbuy := (purchases_polytime pickEar pickEar_polytime).comp ((hp.prod hf).prod hr)
  have hc := repairAll_polytime.comp (((hp.prod hbuy).prod hf).prod hr)
  dsimp only [Function.comp_def] at hc
  exact hc

@[fun_prop] theorem rootSolutions_polytime :
    ComputableInPolyTime rootSolutions encInput (encList encNames) := by
  unfold rootSolutions
  fun_prop

theorem rootSolutions_sublist {I : Input} {y : List ℕ} (hy : y ∈ rootSolutions I) :
    y.Sublist (I.2.2.map Prod.fst) := by
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hy
  exact repairAll_sublist I _ _ r

variable (I : Input) (h : Valid I) (hi : (network I h).IsInstance)

def rootFlags (r : (network I h).Block) : List ℕ :=
  endpointFlags I [(representative I h r).val]

private def rootRepairs (r : (network I h).Block) : Finset (Entry I.2.1) :=
  repairSet I (rootFlags I h r) (representative I h r).val

private theorem rootRun (r : (network I h).Block) :
    Run (graph (network I h) {r} hi.2.1 (rowOrientation I h hi.2.1))
      (matching (network I h) {r}) none ∅ (selection I.2.1 (rootFlags I h r)) := by
  have he := decodeBlocks_singleton I h hi.2.1 r
  have hr := endpointFlags_run I [(representative I h r).val] h hi.2.1
    (by rw [he]; exact singleton_nonempty _) hi.2.2
  rw [he] at hr
  exact hr

theorem rootFlags_empty (r : (network I h).Block)
    (hc : IsFactorCritical (graph (network I h) {r} hi.2.1 (rowOrientation I h hi.2.1) ∅)) :
    selection I.2.1 (rootFlags I h r) = ∅ := by
  have hr := rootRun I h hi r
  generalize selection I.2.1 (rootFlags I h r) = T at *
  cases hr with
  | finish => rfl
  | next step _ => exact (step.charge.not_critical hc).elim

include hi in
/-- At each root, charging the ears and the actual number of repairs
separately keeps the integral rounding in the copy bound. -/
theorem atRoot_cost_nonneg (r : (network I h).Block) (x : Entry I.2.2 → ℝ)
    (h0 : ∀ e, 0 ≤ x e) (hx : (network I h).CutBounds x) :
    let root := (representative I h r).val
    let y := selection I.2.2 (atRoot I root)
    (network I h).Feasible y ∧
      2 * y.card + 2 ≤ 2 * Fintype.card (network I h).Block + ⌊∑ e, x e⌋₊ +
        2 * (repairSet I (endpointFlags I [root]) root).card := by
  let root := (representative I h r).val
  let flags := endpointFlags I [root]
  have hc := (endpointFlags_singleton I h hi r).1
  obtain ⟨hp,hcost⟩ := purchases_spec pickEar I flags h hi pickEar_spec r hc
  obtain ⟨_,hr,hfeas⟩ := repairAll_spec I _ flags root h hi.2.2 hp
  obtain ⟨_,_,_,_,_,hcopy⟩ := computed_block_expansion I h hi
  have hn : 0 ≤ ∑ e, x e := sum_nonneg (fun e _ => h0 e)
  have hz : descentCost (blockGraph I) + Fintype.card (network I h).Block ≤
      ⌊∑ e, x e⌋₊ + 1 := by
    rw [← Nat.floor_add_one hn]
    apply Nat.le_floor
    rw [Nat.cast_add]
    linarith only [hcopy x h0 hx]
  refine ⟨hfeas,?_⟩
  change 2 * (selection I.2.2 (repairAll I (purchases pickEar I flags root) flags root)).card + 2 ≤
    2 * Fintype.card (network I h).Block + ⌊∑ e, x e⌋₊ + 2 * (repairSet I flags root).card
  dsimp only [flags,root] at hcost hr ⊢
  omega

include hi in
theorem atRoot_cost (r : (network I h).Block) (x : Entry I.2.2 → ℝ)
    (hx : (network I h).LPFeasible x) :
    let root := (representative I h r).val
    let y := selection I.2.2 (atRoot I root)
    (network I h).Feasible y ∧
      2 * y.card + 2 ≤ 2 * Fintype.card (network I h).Block + ⌊∑ e, x e⌋₊ +
        2 * (repairSet I (endpointFlags I [root]) root).card :=
  atRoot_cost_nonneg I h hi r x (fun e => (hx.1 e).1) hx.2

include hi in
private theorem chooseRoot_repairs (x : Entry I.2.2 → ℝ)
    (hx : (network I h).LPFeasible x) :
    ∃ r : (network I h).Block,
      (rootRepairs I h r).card + Fintype.card (network I h).Block ≤ ⌊∑ e, x e⌋₊ ∨
      ((rootRepairs I h r).card ≤ 1 ∧ ⌊∑ e, x e⌋₊ = Fintype.card (network I h).Block ∧
        ∀ v, ∃ f, v ∈ (network I h).free f) := by
  by_cases hall : ∀ v, ∃ f, v ∈ (network I h).free f
  · obtain ⟨r,_⟩ := rootKey_spec I h hi
    by_cases hc : IsFactorCritical (graph (network I h) {r} hi.2.1
        (rowOrientation I h hi.2.1) ∅)
    · have he := rootFlags_empty I h hi r hc
      have hR : (rootRepairs I h r).card ≤ 1 := by
        have hle := repairSet_card I (rootFlags I h r) (representative I h r).val h hi.2.1
        rw [he,card_empty,add_zero] at hle
        exact hle
      have hT := (endpointFlags_singleton I h hi r).2 x hx
      have hM : Fintype.card (network I h).Block ≤ ⌊∑ e, x e⌋₊ := by
        apply Nat.le_floor
        exact sub_nonneg.mp ((Nat.cast_nonneg _).trans hT)
      refine ⟨r,?_⟩
      rcases hM.eq_or_lt with heq|hlt
      · exact .inr ⟨hR,heq.symm,hall⟩
      · exact .inl (by omega)
    obtain ⟨f,hf⟩ := restart_exists (network I h) {r} hi.2.1 (rowOrientation I h hi.2.1)
      (singleton_nonempty _) hi.2.2 hc hi.1
    have hs := hf _ (rootRun I h hi (.inl f)) x hx
    refine ⟨.inl f,.inl ?_⟩
    have hr : (rootRepairs I h (.inl f)).card ≤
        1 + (selection I.2.1 (rootFlags I h (.inl f))).card :=
      repairSet_card I _ _ h hi.2.1
    refine (Nat.add_le_add_right hr _).trans (Nat.le_floor ?_)
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith only [hs]
  · push Not at hall
    obtain ⟨v,hv⟩ := hall
    let r : (network I h).Block := .inr ⟨v,hv⟩
    have he : rootRepairs I h r = selection I.2.1 (rootFlags I h r) := by
      ext f
      rw [rootRepairs,mem_repairSet_root I _ h hi.2.1]
      exact or_iff_left Sum.inr_ne_inl
    refine ⟨r,.inl ?_⟩
    rw [he]
    apply Nat.le_floor
    rw [Nat.cast_add]
    exact le_sub_iff_add_le.mp ((endpointFlags_singleton I h hi r).2 x hx)

include hi in
/-- The strict guarantee holds for one of the computed candidates unless
every vertex is matched, the block count is even, and the LP excess is
less than one. The candidate is feasible in all cases. -/
theorem rootSolutions_spec (x : Entry I.2.2 → ℝ) (hx : (network I h).LPFeasible x) :
    ∃ y ∈ rootSolutions I, (network I h).Feasible (selection I.2.2 y) ∧
      (2 * (selection I.2.2 y).card + 1 ≤ 3 * ⌊∑ e, x e⌋₊ ∨
        ((∀ v, ∃ f, v ∈ (network I h).free f) ∧ Even (Fintype.card (network I h).Block) ∧
        (∑ e, x e) < (Fintype.card (network I h).Block : ℝ) + 1)) := by
  obtain ⟨r,hr⟩ := chooseRoot_repairs I h hi x hx
  obtain ⟨hfeas,hcost⟩ := atRoot_cost I h hi r x hx
  refine ⟨atRoot I (representative I h r).val,List.mem_map.mpr
    ⟨_,(mem_blockGraph_vertices I h hi.2.1 _).mpr ⟨r,rfl⟩,rfl⟩,hfeas,?_⟩
  unfold rootRepairs rootFlags at hr
  rcases hr with hR|⟨hR,heq,hall⟩
  · exact .inl (by omega)
  by_cases hev : Even (Fintype.card (network I h).Block)
  · refine .inr ⟨hall,hev,?_⟩
    rw [← heq]
    exact Nat.lt_floor_add_one _
  · rw [Nat.even_iff] at hev
    exact .inl (by omega)

end MAP.Backend
