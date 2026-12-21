/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SharpHit
public import MAP.SharpCharge
public import MAP.SavingBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The strengthened sparse support theorem

Count the unmatched vertices explicitly. They save one third per
vertex in the incidence estimate. The singleton marks have a second
saving, which covers their contribution to the number of promoted links.
The same dyadic thresholds suffice for this sharper estimate.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Filter Topology

variable {V F E : Type} [Fintype F] [Fintype E] [Fintype V]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    {G : Network V F E} {x : E → ℝ} (hi : G.IsInstance) (hx : G.LPFeasible x)

def unmatchedCount (_ : Network V F E) : ℝ :=
  (Fintype.card V : ℝ) - 2 * Fintype.card F

include hi in
omit [DecidableEq F] in
theorem unmatchedCount_eq :
    unmatchedCount G = ((univ.filter fun v => (Cslib.Multigraph.incidence G.free v).card = 0).card : ℝ) := by
  have hv (v : V) :
      (if (Cslib.Multigraph.incidence G.free v).card = 0 then (1 : ℝ) else 0) =
        1 - (Cslib.Multigraph.incidence G.free v).card := by
    rcases (show (Cslib.Multigraph.incidence G.free v).card = 0 ∨
        (Cslib.Multigraph.incidence G.free v).card = 1 by have := hi.2.1 v; omega) with h|h <;> simp [h]
  rw [← sum_boole]
  simp_rw [hv]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,sum_free_incidence]
  rfl

include hi hx in
theorem sharp_threshold_bound {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 4) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 13 / 9 * m G + ((P G x : ℝ) + N G x t - unmatchedCount G) / 3 +
        13 * excess G x / (9 * t) + 6 * weight x t := by
  obtain ⟨A,ha,h3,hc⟩ := get_three (Residual.jain 3) G x t hx ht ht'
  obtain ⟨J,hJ,Z,hz,hh,hb⟩ := sharp_hit_bound hi hx ht ht' h3
  obtain ⟨Q,hQ,hcost⟩ := get_four (Residual.jain 4) G x t hx ht ht' ha h3 hc hz hh
  have hd := sharp_charge_bound G x t hi hx ht ht' J hJ
  refine ⟨Q,hQ,?_⟩
  unfold unmatchedCount
  simp only [div_eq_mul_inv,mul_inv_rev] at hb hd ⊢
  linarith only [hcost,hb,hd,Nat.cast_nonneg (α := ℝ) J.card]

omit [DecidableEq F] [Fintype F] in
private theorem count_support (G : Network V F E) (x : E → ℝ) :
    2 * ((BasicPoint.support x).card : ℝ) ≤ 2 * Fintype.card V + (P G x : ℝ) := by
  have hs : (∑ v, degree G x v) ≤ ∑ v, (2 + (degree G x v - 2)) :=
    sum_le_sum fun _ _ => by omega
  rw [sum_degree,sum_add_distrib,sum_const,smul_eq_mul,card_univ,mul_comm _ (2 : ℕ)] at hs
  exact_mod_cast hs

include hi hx in
theorem sharp_finite_bound {n : ℕ} (hn : 0 < n) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 13 / 9 * (∑ e, x e) + ((P G x : ℝ) - unmatchedCount G) / 3 +
        32 * (∑ e, x e) / n + 10 * (2 : ℝ) ^ (n + 2) * excess G x := by
  obtain ⟨hpos,hm,hξ,hv⟩ := lp_bounds hi hx
  by_cases hp : (P G x : ℝ) - unmatchedCount G ≤ (∑ e, x e) / 6
  · obtain ⟨t,ht,ht',ha⟩ := average_threshold hi hx hn
    obtain ⟨Q,hf,hb⟩ := sharp_threshold_bound hi hx ht ht'
    have hV : (Fintype.card V : ℝ) + unmatchedCount G = 2 * m G := by
      rw [unmatchedCount,m_cast G hi.2.1]
      ring
    have hc : ((Fintype.card V : ℝ) + 12 * (BasicPoint.support x).card) / n ≤
        32 * (∑ e, x e) / n :=
      div_le_div_of_nonneg_right (by linarith only [hV,hv,hm,hp,count_support G x,hpos])
        (Nat.cast_nonneg n)
    refine ⟨Q,hf,?_⟩
    have hn' : 0 ≤ excess G x * t⁻¹ := mul_nonneg hξ (inv_nonneg.mpr ht.le)
    simp only [div_eq_mul_inv,mul_inv_rev] at hb ha hc ⊢
    linarith only [hb,ha,hc,hm,hn',Nat.cast_nonneg (α := ℝ) (N G x t)]
  · obtain ⟨Q,hf,hb⟩ := G.three_halves hi
    have hc : 0 ≤ 32 * (∑ e, x e) / n := by positivity
    have he : 0 ≤ 10 * (2 : ℝ) ^ (n + 2) * excess G x := by positivity
    exact ⟨Q,hf,by linarith only [hb x hx,hp,hpos,hc,he]⟩

attribute [local instance] Sample.fv Sample.ff Sample.fe Sample.dv Sample.df Sample.de

def Sample.unmatched (s : Sample) : ℝ := unmatchedCount s.G

theorem Sample.sharp_estimate (s : Sample) (n : ℕ) (hn : 0 < n) :
    s.optimum ≤ 13 / 9 * s.value + (s.branching - s.unmatched) / 3 + 32 * s.value / n +
      10 * 2 ^ (n + 2) * s.slack := by
  obtain ⟨Q,hQ,hb⟩ := sharp_finite_bound s.valid s.feasible hn
  exact (s.optimum_le Q hQ).trans hb

/-- Theorem D.1 for arbitrary sequences of feasible vectors. -/
theorem sharp_sparse_support (s : ℕ → Sample)
    (ht : Tendsto (fun i => (s i).slack / (s i).value) atTop (𝓝 0)) :
    ∃ err : ℕ → ℝ, Tendsto (fun i => err i / (s i).value) atTop (𝓝 0) ∧
      ∀ i, (s i).optimum ≤ 13 / 9 * (s i).value + ((s i).branching - (s i).unmatched) / 3 + err i :=
  limit_bound (P := fun i => ((s i).branching - (s i).unmatched) / 3)
    (fun i => (s i).value_pos) (fun i => (s i).slack_nonneg) ht
    (fun i => (s i).sharp_estimate)

/-- A ratio tending to three halves forces at least u + (1/6-o(1))L
units of branching in the positive support. -/
theorem sharp_necessary_branching (s : ℕ → Sample)
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, (s i).unmatched + (1 / 6 - ε) * (s i).value ≤ (s i).branching := by
  have ht := Saving.relative_slack s hi
  have h := eventually_branching (P := fun i => ((s i).branching - (s i).unmatched) / 3)
    (fun i => (s i).value_pos) (fun i => (s i).slack_nonneg) ht
    (fun i => (s i).sharp_estimate) hi (ε/3) (by positivity)
  filter_upwards [h] with i h'
  rw [le_div_iff₀ (s i).value_pos] at h'
  linarith only [h']

end MAP.Sparse
