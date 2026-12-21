/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseHit
public import MAP.SparseAverage
public import MAP.SparseRound
public import MAP.SparseCharge
public import MAP.SparseLimit
public import MAP.MainBound
public import MAP.Jain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix D. Sparse support and the limiting bound

The threshold is chosen from a finite geometric sequence. The number
of thresholds is arbitrary and independent of the graph. For every
fixed length of the sequence, the normalized excess term tends to zero.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Filter Topology

variable {V F E : Type} [Fintype F] [Fintype E] [Fintype V]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    {G : Network V F E} {x : E → ℝ} (hi : G.IsInstance) (hx : G.LPFeasible x)

include hi hx in
theorem threshold_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 4) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 13 / 9 * m G + P G x + N G x t +
        5 * excess G x / (3 * t) + 6 * weight x t := by
  obtain ⟨A,ha,h3,hc⟩ := get_three (Residual.jain 3) G x t hx ht ht'
  obtain ⟨Z,hz,hh,hb⟩ := hit_bound hi hx ht ht' h3
  obtain ⟨Q,hQ,hcost⟩ := get_four (Residual.jain 4) G x t hx ht ht' ha h3 hc hz hh
  have hd := charge_bound G x t hi hx ht ht'
  refine ⟨Q,hQ,?_⟩
  simp only [div_eq_mul_inv,mul_inv_rev] at hb hd ⊢
  linarith only [hcost,hb,hd]

include hi hx in
omit [DecidableEq F] in
theorem lp_bounds :
    0 < (∑ e, x e) ∧ (m G : ℝ) ≤ ∑ e, x e ∧ 0 ≤ excess G x ∧
      (Fintype.card V : ℝ) ≤ 2 * ∑ e, x e := by
  have hd := G.degree_bound hi.1 hx.2
  rw [← m_cast G hi.2.1] at hd
  have hf := free_card_twice_le G hi.2.1
  have hv : Fintype.card V ≤ 2 * m G := by unfold m; omega
  have hp : (0 : ℝ) < (m G : ℝ) := by
    exact_mod_cast (show 0 < m G by have := hi.1; omega)
  refine ⟨hp.trans_le hd,hd,sub_nonneg.mpr hd,?_⟩
  exact le_trans (by exact_mod_cast hv : (Fintype.card V : ℝ) ≤ 2 * (m G : ℝ))
    (mul_le_mul_of_nonneg_left hd (by norm_num))

include hi hx in
theorem finite_bound {n : ℕ} (hn : 0 < n) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 13 / 9 * (∑ e, x e) + P G x +
        32 * (∑ e, x e) / n + 10 * (2 : ℝ) ^ (n + 2) * excess G x := by
  obtain ⟨hpos,hm,hξ,hv⟩ := lp_bounds hi hx
  by_cases hp : (P G x : ℝ) ≤ ∑ e, x e
  · obtain ⟨t,ht,ht',ha⟩ := average_threshold hi hx hn
    obtain ⟨Q,hf,hb⟩ := threshold_bound hi hx ht ht'
    have hc : ((Fintype.card V : ℝ) + 12 * (BasicPoint.support x).card) / n ≤
        32 * (∑ e, x e) / n :=
      div_le_div_of_nonneg_right (by linarith only [hv,hm,hp,support_card_le G x hi.2.1])
        (Nat.cast_nonneg n)
    exact ⟨Q,hf,by linarith only [hb,ha,hc,hm]⟩
  · obtain ⟨Q,hf,hb⟩ := G.three_halves hi
    have hc : 0 ≤ 32 * (∑ e, x e) / n := by positivity
    have he : 0 ≤ 10 * (2 : ℝ) ^ (n + 2) * excess G x := by positivity
    exact ⟨Q,hf,by linarith only [hb x hx,hp,hpos,hc,he]⟩

end MAP.Sparse
