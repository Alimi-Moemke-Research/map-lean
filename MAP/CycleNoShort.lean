/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleShort
public import MAP.OptimalSaving
import MAP.EightPairs
import Mathlib.Tactic.Ring

/-!
# Improved bounds on optimal supports without short alternating cycles

With a perfect free matching, the sharper quadratic denominator is
6m−6. Combining that estimate with the short-cycle inequalities gives
two explicit improvements on the factor three halves.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset MAP.Sparse Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (x : E → ℝ)

private theorem perfect_quadratic (hp : ∀ v, (incidence G.free v).card = 1)
    (hn : 2 ≤ Fintype.card F) (hx : G.LPFeasible x)
    (ho : ∀ y, G.LPFeasible y → (∑ e, x e) ≤ ∑ e, y e) :
    0 < (∑ e, x e) ∧ ∃ Q, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 3 / 2 * (∑ e, x e) - ((∑ e, x e) - Fintype.card F) ^ 2 /
        (6 * (Fintype.card F : ℝ) - 6) := by
  have hi := perfect_instance G x hp hn hx
  have hm : m G = Fintype.card F := by
    unfold m
    rw [perfect_card G hp]
    omega
  have he : 2 * (Saving.rankBudget G : ℝ) = 6 * (Fintype.card F : ℝ) - 6 := by
    rw [Saving.rankBudget,hm,Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_mul,
      Nat.cast_ofNat,Nat.cast_ofNat]
    ring
  obtain ⟨Q,hQ,hc⟩ := Saving.optimal_quadratic G hi (by rwa [hm]) x hx ho
  rw [excess,hm,he] at hc
  exact ⟨(Saving.mass_bounds hi hx.2).1,Q,hQ,hc⟩

omit [DecidableEq F] in
private theorem choose_cheaper {a b : ℝ} {Q R : Finset E}
    (hQ : G.Feasible Q) (hR : G.Feasible R) (ha : (Q.card : ℝ) ≤ a) (hb : (R.card : ℝ) ≤ b) :
    ∃ U, G.Feasible U ∧ (U.card : ℝ) ≤ a ∧ (U.card : ℝ) ≤ b := by
  rcases le_total (Q.card : ℝ) R.card with h|h
  · exact ⟨Q,hQ,ha,h.trans hb⟩
  · exact ⟨R,hR,h.trans ha,hb⟩

/-- Absence of alternating cycles on two to six pairs in the optimal support. -/
theorem six_no_short (hp : ∀ v, (incidence G.free v).card = 1)
    (hn : 2 ≤ Fintype.card F) (hx : G.LPFeasible x)
    (ho : ∀ y, G.LPFeasible y → (∑ e, x e) ≤ ∑ e, y e) (hshort : packing G x 6 = 0) :
    ∃ Q, G.Feasible Q ∧ (Q.card : ℝ) ≤ (3 / 2 - 1 / 32412) * ∑ e, x e := by
  obtain ⟨hL,P,hP,hq⟩ := perfect_quadratic G x hp hn hx ho
  obtain ⟨R,hR,hc⟩ := six_bound G x hp hn hx
  rw [hshort,Nat.cast_zero,mul_zero,add_zero] at hc
  obtain ⟨Q,hQ,hs,he⟩ := choose_cheaper G hR hP hc hq
  exact ⟨Q,hQ,CycleSavings.no_short_optimal hn hL hs he⟩

/-- Absence of alternating cycles on two to eight pairs in the optimal support. -/
theorem eight_no_short (hp : ∀ v, (incidence G.free v).card = 1)
    (hn : 2 ≤ Fintype.card F) (hx : G.LPFeasible x)
    (ho : ∀ y, G.LPFeasible y → (∑ e, x e) ≤ ∑ e, y e) (hshort : packing G x 8 = 0) :
    ∃ Q, G.Feasible Q ∧ (Q.card : ℝ) ≤ (3 / 2 - 1 / 6732) * ∑ e, x e := by
  obtain ⟨hL,P,hP,hq⟩ := perfect_quadratic G x hp hn hx ho
  obtain ⟨R,hR,hc⟩ := eight_bound G x hp hn hx
  rw [hshort,Nat.cast_zero,mul_zero,add_zero] at hc
  obtain ⟨Q,hQ,hs,he⟩ := choose_cheaper G hR hP hc hq
  exact ⟨Q,hQ,EightPairs.no_short_optimal hn hL hs he⟩

end MAP.CycleJoin
