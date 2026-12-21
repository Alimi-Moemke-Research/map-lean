/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AllSupports
public import MAP.CycleAsymptotic
public import MAP.PerfectReduction
public import MAP.Near
import Mathlib.Tactic.Linarith

/-!
# Simultaneous necessary conditions in Section 9

Use one index for all LP optima on the instance, including optima
chosen after that index. The reduction to perfect free matchings
preserves the two values at each index. The alternating cycles are
in the transformed instances.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Filter Topology Cslib.Multigraph
attribute [local instance] Sample.fv Sample.ff Sample.fe Sample.dv Sample.df Sample.de

def Sample.OptimalLP (s : Sample) : Prop :=
  ∀ y, s.G.LPFeasible y → s.value ≤ ∑ e, y e

/-- All feasible vectors of no greater value have small degree slack,
many small coordinates and the required branching. -/
def Sample.Restrictions (s : Sample) (ε : ℝ) (y : s.E → ℝ) : Prop :=
  excess s.G y ≤ ε * s.value ∧
  (1 / 8 - ε) * s.value ≤ Near.D y - Near.B y ∧
  (1 / 2 - ε) * s.value ≤
    ((univ.filter fun e => 0 < y e ∧ y e < 1 / 2).card : ℝ) ∧
  s.unmatched + (1 / 6 - ε) * s.value ≤ P s.G y

theorem all_restrictions (s : ℕ → Sample)
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ y, (s i).G.LPFeasible y → (∑ e, y e) ≤ (s i).value →
      (s i).Restrictions ε y := by
  have hc := hi.eventually_const_lt (show 3 / 2 - ε / 3 < 3 / 2 by linarith)
  have ht := (Saving.relative_slack s hi).eventually_lt_const hε
  filter_upwards [hc,ht,all_supports_branching s hi ε hε] with i h h' hb
  intro y hy hv
  obtain ⟨hd,hn⟩ := Near.necessary (s i).G y hy (s i).optimum (s i).optimum_le
  have hi' := (lt_div_iff₀ (s i).value_pos).mp h
  have hs := (div_lt_iff₀ (s i).value_pos).mp h'
  have he := mul_pos hε (s i).value_pos
  refine ⟨?_,?_,?_,hb y hy hv⟩
  · change (∑ e, y e) - m (s i).G ≤ ε * (s i).value
    change (s i).value - m (s i).G < ε * (s i).value at hs
    linarith only [hs,hv]
  · linarith only [hd,hi',he,hv]
  · linarith only [hn,hi',hv]

theorem Sample.perfect_optima (s : Sample) (ho : s.OptimalLP) :
    ∃ t : Sample, t.OptimalLP ∧ (∀ v, (incidence t.G.free v).card = 1) ∧
      t.optimum = s.optimum ∧ t.value = s.value ∧ m t.G = m s.G ∧
      (Function.Injective (Sum.elim s.G.free s.G.paid) →
        Function.Injective (Sum.elim t.G.free t.G.paid)) := by
  classical
  obtain ⟨W,F,E,fw,dw,ff,fe,de,G,hg,hp,hs,_,hm,_,hi,hf⟩ :=
    PerfectSplit.perfect_reduction s.G s.valid
  obtain ⟨x,hx,hv⟩ := (hf s.value).mp ⟨s.x,s.feasible,le_rfl⟩
  let t : Sample := { V := W, F := F, E := E, G := G, x := x, valid := hg, feasible := hx }
  have hlo (y : E → ℝ) (hy : G.LPFeasible y) : s.value ≤ ∑ e, y e := by
    obtain ⟨z,hz,hzy⟩ := (hf (∑ e, y e)).mpr ⟨y,hy,le_rfl⟩
    exact (ho _ hz).trans hzy
  refine ⟨t,fun y hy => hv.trans (hlo y hy),hp,?_,le_antisymm hv (hlo x hx),?_,hs⟩
  · apply le_antisymm
    · obtain ⟨P,hP,hc⟩ := s.optimum_attained
      obtain ⟨Q,hQ,hq⟩ := (hi P.card).mp ⟨P,hP,le_rfl⟩
      rw [hc]
      exact (t.optimum_le Q hQ).trans (Nat.cast_le.mpr hq)
    · obtain ⟨Q,hQ,hc⟩ := t.optimum_attained
      obtain ⟨P,hP,hr⟩ := (hi Q.card).mpr ⟨Q,hQ,le_rfl⟩
      rw [hc]
      exact (s.optimum_le P hP).trans (Nat.cast_le.mpr hr)
  · change Fintype.card W - Fintype.card F = Fintype.card s.V - Fintype.card s.F
    omega

/-- For any sequence of optimal LP solutions approaching three halves,
choose a sequence with perfect free matchings and the same two optima.
One index works for all the restrictions on both sequences. -/
theorem perfect_sequence (s : ℕ → Sample) (ho : ∀ i, (s i).OptimalLP)
    (hi : Tendsto (fun i => (s i).optimum / (s i).value) atTop (𝓝 (3 / 2))) :
    ∃ t : ℕ → Sample,
      (∀ i, (t i).OptimalLP ∧ (∀ v, (incidence (t i).G.free v).card = 1) ∧
        (t i).optimum = (s i).optimum ∧ (t i).value = (s i).value ∧ m (t i).G = m (s i).G ∧
        (Function.Injective (Sum.elim (s i).G.free (s i).G.paid) →
          Function.Injective (Sum.elim (t i).G.free (t i).G.paid))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        (∀ x, (s i).G.LPFeasible x → (∑ e, x e) ≤ (s i).value → (s i).Restrictions ε x) ∧
        (∀ y, (t i).G.LPFeasible y → (∑ e, y e) ≤ (t i).value →
          (t i).Restrictions ε y ∧
          1 / 29 - ε ≤ (CycleJoin.packing (t i).G y 6 : ℝ) / (t i).value ∧
          1 / 15 - ε ≤ (CycleJoin.packing (t i).G y 8 : ℝ) / (t i).value) := by
  choose t ht using fun i => (s i).perfect_optima (ho i)
  have he : (fun i => (t i).optimum / (t i).value) =
      fun i => (s i).optimum / (s i).value := by
    funext i
    rw [(ht i).2.2.1,(ht i).2.2.2.1]
  have hi' : Tendsto (fun i => (t i).optimum / (t i).value) atTop (𝓝 (3 / 2)) := by
    rw [he]
    exact hi
  refine ⟨t,ht,?_⟩
  intro ε hε
  filter_upwards [all_restrictions s hi ε hε, all_restrictions t hi' ε hε,
    CycleJoin.eventually_packing t (fun i => (ht i).2.1) hi' ε hε] with i h h' hp
  exact ⟨h,fun y hy hv => ⟨h' y hy hv,hp y hy hv⟩⟩

end MAP.Sparse
