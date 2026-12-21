/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleJoinCore
public import MAP.Contraction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Paid mass between blocks

A block cut contains only paid links. Summing the singleton cuts
after contraction of the matching counts every external link twice.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.Contraction

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] (G : Network V F E) (z : E → ℝ)

omit [Fintype V] in
theorem external_sum (hm : G.FreeMatching) (hz : ∀ e, 0 ≤ z e) :
    (∑ e ∈ external G z, z e) = ∑ e : Live G.paid (G.blockOf hm), z e.val := by
  let L := univ.filter (fun e => ¬ ((G.paid e).map (G.blockOf hm)).IsDiag)
  have he (e) : e ∈ L ↔ ∀ f, G.paid e ≠ G.free f := by
    simp [L,G.blockOf_paid_isDiag_iff hm,eq_comm]
  have hL : (∑ e ∈ L, z e) = ∑ e : Live G.paid (G.blockOf hm), z e.val :=
    sum_subtype L (p := fun e => ¬ ((G.paid e).map (G.blockOf hm)).IsDiag)
      (by intro i; simp [L]) z
  rw [← hL]
  refine sum_subset (fun e h => (he e).mpr ((mem_external G z).mp h).2) ?_
  intro e h hn
  exact le_antisymm (le_of_not_gt fun hp =>
    hn ((mem_external G z).mpr ⟨hp,(he e).mp h⟩)) (hz e)

theorem block_mass (hm : G.FreeMatching) (hz : ∀ e, 0 ≤ z e) (hb : G.CutBounds z)
    (hn : 2 ≤ Fintype.card G.Block) :
    (Fintype.card G.Block : ℝ) ≤ ∑ e ∈ external G z, z e := by
  have hc := sum_le_sum (s := (univ : Finset G.Block)) fun b _ =>
    G.block_cut_bound hm hb (isNonTrivialCut_singleton hn b)
  rw [Network.sum_singletons (project G.paid (G.blockOf hm)) (fun e => e.property) (fun e => z e.val),
    sum_const,nsmul_eq_mul,card_univ] at hc
  rw [external_sum G z hm hz]
  linarith

theorem external_mass (hp : ∀ v, (incidence G.free v).card = 1)
    (hz : ∀ e, 0 ≤ z e) (hb : G.CutBounds z) (hn : 2 ≤ Fintype.card F) :
    (Fintype.card F : ℝ) ≤ ∑ e ∈ external G z, z e := by
  have hm : G.FreeMatching := fun v => (hp v).le
  have hcard : Fintype.card G.Block = Fintype.card F := by
    rw [G.card_block hm,perfect_card G hp]
    omega
  rw [← hcard]
  exact block_mass G z hm hz hb (by omega)

end MAP.CycleJoin
