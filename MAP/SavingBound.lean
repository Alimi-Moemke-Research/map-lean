/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SavingRecursion
public import MAP.CutBasis
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The cost inequality of Theorem B.1

The set of paid labels is chosen before the comparison vector. The argument
uses a sparse feasible point of no greater cost. It also applies without
unit upper bounds, provided the full graph is feasible with distinct labels.
The minimization over a finite set here proves existence only.
-/

@[expose] public section
namespace MAP.Saving

open Finset MAP.Endpoint MAP.Sparse

variable {V F E : Type} [Fintype F] [Fintype E] [Fintype V]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] {G : Network V F E}
    {x : E → ℝ} (hi : G.IsInstance)

include hi in
omit [DecidableEq F] in
theorem mass_bounds (hx : G.CutBounds x) :
    0 < (∑ e, x e) ∧ (m G : ℝ) ≤ ∑ e, x e ∧ (Fintype.card V : ℝ) ≤ 2 * ∑ e, x e := by
  have hd := G.degree_bound hi.1 hx
  rw [← m_cast G hi.2.1] at hd
  have hf := G.free_count hi.2.1
  have hv : Fintype.card V ≤ 2 * m G := by unfold m; omega
  have hp : (0 : ℝ) < (m G : ℝ) := by
    exact_mod_cast (show 0 < m G by have := hi.1; omega)
  refine ⟨hp.trans_le hd,hd,?_⟩
  exact le_trans (by exact_mod_cast hv : (Fintype.card V : ℝ) ≤ 2 * (m G : ℝ))
    (mul_le_mul_of_nonneg_left hd (by norm_num))

include hi in
/-- Each real lower bound on integral costs satisfies the quadratic estimate. -/
theorem bound {q : ℝ} (hq : ∀ Q, G.Feasible Q → q ≤ Q.card)
    (h0 : ∀ e, 0 ≤ x e) (hx : G.CutBounds x) :
    q ≤ 3 * (∑ e, x e) / 2 - excess G x ^ 2 / (8 * ∑ e, x e) := by
  obtain ⟨hl,hm,hv⟩ := mass_bounds hi hx
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V from lt_of_lt_of_le (by decide) hi.1)
  obtain ⟨y,hy0,hy,hyx,hsp⟩ := TightRows.exists_sparse G x ⟨r⟩ h0 hx
  obtain ⟨o⟩ := orientation_exists G hi.2.1
  let A : Finset G.Block := {G.blockOf hi.2.1 r}
  apply optimize (Nat.cast_nonneg (m G)) hl hm
  intro a _ ha
  obtain ⟨Q,hf,hcost⟩ := recurse a ha _ G hi r o y hy0 hy le_rfl
  have he := remaining_le G A hi.2.1 o (S := ∅) hi.1 hy
  have hm' : Fintype.card G.Block = m G := G.card_block hi.2.1
  rw [hm'] at he hcost
  have he' : remaining G A hi.2.1 o y ∅ ≤ 2 * ((∑ e, x e) - m G) :=
    by linarith only [he,hyx]
  have hs : candidates G A hi.2.1 o y ∅ ⊆ BasicPoint.support y :=
    fun d hd => BasicPoint.mem_support.mpr (mem_filter.mp hd).2.1
  have hs' : ((candidates G A hi.2.1 o y ∅).card : ℝ) ≤ 2 * Fintype.card V := by
    exact_mod_cast (card_le_card hs).trans (hsp.trans (Nat.sub_le _ _))
  have hs'' : ((candidates G A hi.2.1 o y ∅).card : ℝ) ≤ 4 * ∑ e, x e :=
    by linarith only [hs',hv]
  linarith only [hq Q hf,hcost,hyx,mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hs'' (sq_nonneg a)]

include hi in
theorem quadratic :
    ∃ Q : Finset E, G.Feasible Q ∧
      ∀ x : E → ℝ, (∀ e, 0 ≤ x e) → G.CutBounds x →
        (Q.card : ℝ) ≤ 3 * (∑ e, x e) / 2 - excess G x ^ 2 / (8 * ∑ e, x e) := by
  classical
  let T := univ.filter G.Feasible
  have hn : T.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,hi.2.2⟩⟩
  obtain ⟨Q,hQ,hmin⟩ := exists_min_image T Finset.card hn
  refine ⟨Q,(mem_filter.mp hQ).2,fun _ => bound hi ?_⟩
  exact fun P hp => Nat.cast_le.mpr (hmin P (mem_filter.mpr ⟨mem_univ _,hp⟩))

attribute [local instance] Sample.fv Sample.ff Sample.fe Sample.dv Sample.df Sample.de

theorem sample_bound (s : Sample) :
    s.optimum ≤ 3 * s.value / 2 - s.slack ^ 2 / (8 * s.value) :=
  bound s.valid s.optimum_le (fun e => (s.feasible.1 e).1) s.feasible.2

theorem sample_normalized (s : Sample) {α : ℝ} (hα : 0 ≤ α) (hξ : α * s.value ≤ s.slack) :
    s.optimum ≤ (3 / 2 - α ^ 2 / 8) * s.value :=
  normalized_of_slack s.value_pos hα hξ (sample_bound s)

open Filter Topology

/-- Ratio convergence alone forces the relative slack to vanish. -/
theorem relative_slack (s : ℕ → Sample)
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2))) :
    Tendsto (fun i => (s i).slack / (s i).value) atTop (𝓝 0) :=
  slack_limit s (fun i => sample_bound (s i)) hi

/-- The last implication in Theorem D.1. -/
theorem necessary_branching (s : ℕ → Sample)
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, 1 / 18 - ε ≤ (s i).branching / (s i).value :=
  branching_lower s (relative_slack s hi) hi ε hε

end MAP.Saving
