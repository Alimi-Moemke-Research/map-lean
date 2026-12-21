/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GridCorrect
public import GridTime
public import SavingMargin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous quadratic savings from the graph alone

With N equal to one more than the number of paid links, an additive
error of 1/(256 N²) suffices. For L - m at least one quarter, we use
the three units saved in the support count. Otherwise integrality gives
2|Q| ≤ 3m. Both estimates apply to the same output list.
-/

@[expose] public section
namespace MAP.Backend.Grid

open Finset MAP.Sparse Turing.MultiTapeTM

def solve (I : Input) : List ℕ := Saving.solve (I,approx I)

/-- A single graph-only output meets the quadratic bound for every
nonnegative feasible vector, even without upper bounds on paid links. -/
theorem simultaneous_polytime :
    ComputableInPolyTime solve encInput encNames ∧
    ∀ (I : Input) (h : Valid I), (network I h).IsInstance →
      let ys := solve I
      let G := network I h
      ys.Nodup ∧ (∀ k ∈ ys, k ∈ I.2.2.map Prod.fst) ∧ G.Feasible (selection I.2.2 ys) ∧
      ∀ x : Entry I.2.2 → ℝ, (∀ e, 0 ≤ x e) → G.CutBounds x →
        let L := ∑ e, x e
        (ys.length : ℝ) ≤ 3 * L / 2 - (L - m G) ^ 2 / (8 * L) := by
  refine ⟨Saving.solve_time.comp (ComputableInPolyTime.id'.prod approx_time),?_⟩
  intro I h hi
  obtain ⟨hp,hd,hy,hf,hcost⟩ := approx_spec I h hi
  obtain ⟨hn,hk,hfeas,_⟩ := Saving.solve_budget I h (approx I) hi hp hd hy hf
  refine ⟨hn,hk,hfeas,?_⟩
  intro x h0 hx
  let G := network I h
  let L := ∑ e, x e
  have hn' : 1 ≤ (N I : ℝ) := by exact_mod_cast N_pos I
  obtain ⟨hl,hm,_⟩ := MAP.Saving.mass_bounds hi hx
  have hm0 : 0 ≤ (m G : ℝ) := Nat.cast_nonneg _
  rcases le_total L (N I : ℝ) with hle|hle
  · have hb (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1) :
        2 * ((solve I).length : ℝ) ≤
          2 * m G + L + (1-a)*(2*(L - m G)) + a^2*(4*L - 3) + 3 / (256 * (N I : ℝ)^2) := by
      have hh := Saving.solve_margin I h (approx I) hi hp hd hy hf L _ hm
        (by positivity) (hcost x h0 hx) a ha0 ha
      rw [← mul_div_assoc,mul_one] at hh
      exact hh
    rcases le_total (1 / 4) (L - m G) with hgap|hgap
    · exact MAP.Saving.optimize_approx hm0 hl hn' hle hgap hb
    · apply MAP.Saving.integral_suffices hl hm hn' hgap
      change 2 * ((solve I).length : ℝ) ≤ 3 * L + _
      linarith only [hb 0 le_rfl zero_le_one]
  · have hs : (solve I).length ≤ Fintype.card (Entry I.2.2) := by
      rw [solve,← selection_card h.2 hn hk]
      exact card_le_univ _
    apply MAP.Saving.trivial_suffices hm0 hl hm
    exact (Nat.cast_le.mpr (hs.trans (Nat.le_of_succ_le (paid_count I h).le))).trans hle

end MAP.Backend.Grid
