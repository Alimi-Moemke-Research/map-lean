/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleJoinMass
public import MAP.PositiveSupport
import MAP.OptimalSaving
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Reduction to a sparse fractional vector on the original support

Restrict the unboxed problem to the positive labels of the given boxed
vector. The rank bound supplies a sparse feasible point of no greater
cost. Capping its entries at two preserves every cut inequality.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph MAP.BasicPoint

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E)

omit [DecidableEq E] in
theorem cap_two (y : E → ℝ) (hy : ∀ e, 0 ≤ y e) (hb : G.CutBounds y) :
    G.CutBounds (fun e => min (y e) 2) := by
  intro S hs
  by_cases h : ∀ e ∈ edgeCut G.paid S, y e ≤ 2
  · have he := sum_congr (s₁ := edgeCut G.paid S) rfl (fun e he => min_eq_left (h e he))
    rw [he]
    exact hb S hs
  push Not at h
  obtain ⟨e,he,hlt⟩ := h
  have hh := single_le_sum (f := fun i => min (y i) 2)
    (fun i _ => le_min (hy i) (by norm_num)) he
  rw [min_eq_right hlt.le] at hh
  exact hh.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))

/-- Sparse unboxed replacement on the same label type. No positive
label is introduced outside the given support. -/
theorem reduce (x : E → ℝ) (hp : ∀ v, (incidence G.free v).card = 1)
    (hn : 2 ≤ Fintype.card F) (hx : G.LPFeasible x) :
    ∃ z : E → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 2) ∧ G.CutBounds z ∧
      (∀ e, 0 < z e → 0 < x e) ∧ (∑ e, z e) ≤ (∑ e, x e) ∧
      (support z).card + 3 ≤ 3 * Fintype.card F ∧
      (external G z).card + 3 ≤ 3 * Fintype.card F := by
  let P := support x
  let R := G.restrictPaid P
  have hcard := perfect_card G hp
  have hi : R.IsInstance := by
    refine ⟨by omega, fun v => (hp v).le, (G.restrictPaid_feasible P univ).mpr ?_⟩
    rw [Network.paidInclusion_univ]
    exact G.support_feasible hx
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hr := G.restrictPaid_lpFeasible P hx (Subset.refl _)
  obtain ⟨y,hy,hb,hle,hrank⟩ :=
    Saving.sparse_unboxed R hi r (fun e => x e.val) (fun e => (hr.1 e).1) hr.2
  let z (e : E) := if h : e ∈ P then min (y ⟨e,h⟩) 2 else 0
  have hz (e : E) : 0 ≤ z e ∧ z e ≤ 2 := by
    unfold z
    split
    · exact ⟨le_min (hy _) (by norm_num),min_le_right _ _⟩
    · norm_num
  have he (e : ↥P) : z e.val = min (y e) 2 := by simp [z,e.property]
  have hs : support z ⊆ P := by
    intro e h
    by_contra hn
    have := mem_support.mp h
    simp [z,hn] at this
  have hcut : G.CutBounds z := by
    intro S hS
    rw [← G.restrictPaid_cut_sum P (fun e => (hz e).1) hs S]
    simp only [he]
    exact cap_two R y hy hb S hS
  have htotal : (∑ e, z e) ≤ ∑ e, x e := by
    rw [← Network.restrictPaid_total P (fun e => (hz e).1) hs,
      ← Network.restrictPaid_total P (fun e => (hx.1 e).1) (Subset.refl _)]
    exact (sum_le_sum (fun e _ => (he e).le.trans (min_le_left _ _))).trans hle
  have hsubset : support z ⊆ (support y).map (Network.paidInclusion P) := by
    intro e h
    let i : ↥P := ⟨e,hs h⟩
    exact mem_map.mpr ⟨i,mem_support.mpr ((mem_support.mp h).trans_le
      ((he i).le.trans (min_le_left _ _))),rfl⟩
  have hsparse : (support z).card + 3 ≤ 3 * Fintype.card F := by
    have h := card_le_card hsubset
    rw [card_map] at h
    unfold Saving.rankBudget Sparse.m at hrank
    omega
  have ha : external G z ⊆ support z :=
    fun _ h => mem_support.mpr ((mem_external G z).mp h).1
  exact ⟨z,hz,hcut,fun e h => mem_support.mp (hs (mem_support.mpr h)),htotal,hsparse,
    (Nat.add_le_add_right (card_le_card ha) _).trans hsparse⟩

end MAP.CycleJoin
