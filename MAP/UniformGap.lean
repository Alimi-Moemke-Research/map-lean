/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EvenPrism
public import MAP.OddCycle
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exact integrality gaps for all uniform demands on half-integral optima

The least factor is attained by the augmented prism at positive even
demand. At odd demand the cycle ratios tend to two.
-/

@[expose] public section
namespace MAP.UniformGap

open Finset Half

/-- Valid factors for the boxed LP on instances admitting a half-integral
optimum. The flag restricts the class to simple graphs when true. -/
def factors (q : ℕ) (simple : Bool) : Set ℝ :=
  {c | ∀ (V F E : Type) [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E),
    2 ≤ Fintype.card V → (simple = true → Function.Injective (Sum.elim G.free G.paid)) →
    ∀ x, G.UniformLP q x → HalfIntegral x →
    (∀ y, G.UniformLP q y → (∑ e, x e) ≤ ∑ e, y e) →
    ∃ Q, G.UniformFeasible q Q ∧ (Q.card : ℝ) ≤ c * (∑ e, x e)}

noncomputable def factor (q : ℕ) : ℝ := if 2 ∣ q then 4/3 else 2

theorem upper (q : ℕ) (simple : Bool) : factor q ∈ factors q simple := by
  intro V F E _ _ _ _ _ _ G _ _ x hx hh _
  have hn : (0 : ℝ) ≤ (ones x).card := Nat.cast_nonneg _
  unfold factor
  split
  next h =>
    obtain ⟨Q,hq,_,hb⟩ := uniform_even_bound G x h hx hh
    exact ⟨Q,hq,by linarith only [hn,hb]⟩
  next =>
    obtain ⟨Q,hq,_,hb⟩ := uniform_support_bound G x hx hh
    exact ⟨Q,hq,by linarith only [hn,hb]⟩

theorem even_lower (r : ℕ) {c : ℝ} (hc : c ∈ factors (2*r+2) false) :
    4/3 ≤ c := by
  obtain ⟨_,_,hi,hx,hh,hs,hl⟩ := EvenPrism.exact_optima r
  obtain ⟨Q,hq,hb⟩ := hc _ _ _ (EvenPrism.network r) Prism.instance_ok.1 (by simp)
    Prism.halfPoint hx hh (fun y hy => hs.trans_le (hl y hy))
  rw [hs] at hb
  have hn : (4 : ℝ) ≤ Q.card := by exact_mod_cast hi Q hq
  linarith only [hb,hn]

theorem odd_lower (r : ℕ) {c : ℝ} (hc : c ∈ factors (2*r+1) false) :
    2 ≤ c := by
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt ((2 : ℝ) / (2-c))
  have hd := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  obtain ⟨hx,hh,hs,hl,_,hi⟩ := OddCycle.exact_optima n r
  obtain ⟨Q,hq,hb⟩ := hc _ _ _ (OddCycle.cycleNet n r) (by simp) (by simp)
    (OddCycle.halfPoint n) hx hh (fun y hy => hs.trans_le (hl y hy))
  rw [hs] at hb
  have hi' : (n : ℝ)+1 ≤ Q.card := by exact_mod_cast hi Q hq
  linarith only [hi',hb,hd,h]

theorem sharp_gap {q : ℕ} (hq : 0 < q) : IsLeast (factors q false) (factor q) := by
  refine ⟨upper q false,fun c hc => ?_⟩
  unfold factor
  split
  next h =>
    obtain ⟨r,rfl⟩ : ∃ r, q = 2*r+2 := ⟨q/2 - 1,by omega⟩
    exact even_lower r hc
  next h =>
    obtain ⟨r,rfl⟩ : ∃ r, q = 2*r+1 := ⟨q/2,by omega⟩
    exact odd_lower r hc

end MAP.UniformGap
