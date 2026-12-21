/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EvenRounding
public import MAP.Half
public import MAP.Prism
import Mathlib.Tactic.Linarith

/-!
# The sharp bound for supplied half-integral vectors

The mandatory graph can be arbitrary. The lower bound uses a simple
instance with a perfect mandatory matching.
-/

@[expose] public section
namespace MAP.Half

open Finset MAP.EvenCuts

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (x : E → ℝ)

theorem half_integral_bound (hx : G.LPFeasible x) (hh : HalfIntegral x) :
    ∃ Q : Finset E, G.Feasible Q ∧ Q.card ≤ (ones x).card + 2 * (halves x).card / 3 ∧
      3 * (Q.card : ℝ) ≤ 4 * (∑ e, x e) - (ones x).card :=
  of_moves G x hx hh (fun _ hz => move_exists hz (dvd_refl 4))

/-- The factor holds against every feasible vector if a half-integral
optimum exists. The optimum is used here as an existence hypothesis. -/
theorem four_thirds (hx : G.LPFeasible x) (hh : HalfIntegral x)
    (hopt : ∀ y, G.LPFeasible y → (∑ e, x e) ≤ ∑ e, y e) :
    ∃ Q : Finset E, G.Feasible Q ∧
      ∀ y, G.LPFeasible y → 3 * (Q.card : ℝ) ≤ 4 * (∑ e, y e) := by
  obtain ⟨Q,hq,_,hb⟩ := half_integral_bound G x hx hh
  refine ⟨Q,hq,fun y hy => ?_⟩
  have hn : (0 : ℝ) ≤ (ones x).card := Nat.cast_nonneg _
  linarith only [hn,hb,hopt y hy]

/-- The gap is exactly 4/3 on the subclass admitting a half-integral optimum. -/
theorem sharp_gap :
    IsLeast {c : ℝ | ∀ (V F E : Type) [Fintype V] [Fintype F] [Fintype E]
        [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E),
      G.IsInstance → ∀ x, G.LPFeasible x → HalfIntegral x →
      (∀ y, G.LPFeasible y → (∑ e, x e) ≤ ∑ e, y e) →
      ∃ Q, G.Feasible Q ∧ (Q.card : ℝ) ≤ c * (∑ e, x e)} (4 / 3) := by
  constructor
  · intro V F E _ _ _ _ _ _ G _ x hx hh hopt
    obtain ⟨Q,hq,hb⟩ := four_thirds G x hx hh hopt
    exact ⟨Q,hq,by linarith only [hb x hx]⟩
  intro c hc
  by_contra! h
  obtain ⟨hi,hx,he,hgap⟩ := Prism.gap_witness h
  obtain ⟨_,_,_,_,_,_,_,_,hcost,hopt⟩ := Prism.exact_optima
  obtain ⟨Q,hq,hb⟩ := hc _ _ _ Prism.network hi Prism.halfPoint hx
    (fun e => .inr (.inl (he e))) (fun y hy => hcost.trans_le (hopt y hy))
  exact (hgap Q hq).not_ge hb

end MAP.Half
