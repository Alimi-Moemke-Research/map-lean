/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GridInvariant
public import MAP.ApproxPotential
public import MAP.ApproxSaving
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# An additive approximation to the unboxed cut optimum

Compare the integer trial vector to the given feasible vector multiplied
by D + N. A deficient cut requires at least one unit of paid capacity.
The extra N units per unit of capacity make the squared distance decrease
when we raise the crossing coordinates. At feasible trials above the cost
target, lowering the positive coordinates also decreases this distance.
-/

@[expose] public section
namespace MAP.Backend.Grid

open Finset MAP.Approx Cslib.Multigraph

variable (I : Input) (h : Valid I)

include h in
theorem paid_count : Fintype.card (Entry I.2.2) + 1 = N I := by
  rw [← Fintype.card_congr (Face.indexEquiv I.2.2 h.2),Fintype.card_fin]
  rfl

theorem step_best (s : State) : (step I s).2.sum ≤ s.2.sum := by
  dsimp only [step]
  split
  · exact le_rfl
  · split
    · assumption
    · exact le_rfl

theorem step_trial (s : State)
    (hs : 0 ≤ Face.slack (Face.cutSep I 2 (s.1,D I)) (s.1,D I)) :
    (step I s).2.sum ≤ s.1.sum := by
  simp only [step,ite_eq_right (not_lt.mpr hs)]
  split
  · exact le_rfl
  · exact le_of_not_ge (by assumption)

variable (x : Entry I.2.2 → ℝ) (h0 : ∀ e, 0 ≤ x e) (hx : (network I h).CutBounds x)

noncomputable def target : ℝ := ((D I : ℝ) + N I) * (∑ e, x e) + N I
noncomputable def scaled (e : Entry I.2.2) : ℝ := ((D I : ℝ) + N I) * x e

include h0 hx in
theorem progress (s : State) (hs : Inv I h s) (hb : target I x < ((step I s).2.sum : ℝ)) :
    energy (scaled I x) (raw I h (step I s).1) + 1 ≤ energy (scaled I x) (raw I h s.1) := by
  have hN : Fintype.card (Entry I.2.2) < N I := Nat.lt_of_succ_le (paid_count I h).le
  by_cases hc : Face.slack (Face.cutSep I 2 (s.1,D I)) (s.1,D I) < 0
  · obtain ⟨S,ht,hcut,he⟩ := cut_bad I h s.1 hs.1.1 hs.1.2 hc
    simp only [step,ite_eq_left hc,he]
    exact cut_progress x _ (N I) (D I) _ _ hN (D_pos I) (raw_nonneg I h _ hs.1) (hx S ht) hcut
  · have hh := hb.trans_le (Int.cast_le.mpr (step_trial I s (le_of_not_gt hc)))
    rw [raw_sum I h s.1 hs.1.1] at hh
    simp only [step,ite_eq_right hc,raw_lower I h _ hs.1.1]
    exact cost_progress x _ (N I) (D I) hN h0 hh

include h0 hx in
theorem cumulative (hi : (network I h).IsInstance) (n : ℕ)
    (hb : target I x < (((step I)^[n] (start I)).2.sum : ℝ)) :
    energy (scaled I x) (raw I h ((step I)^[n] (start I)).1) + n ≤
      energy (scaled I x) (fun _ => 0) := by
  induction n with
  | zero => simp [raw_start]
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hb ⊢
    have hh := progress I h x h0 hx _ (run_inv I h hi n) hb
    have hp := ih (hb.trans_le (Int.cast_le.mpr (step_best I _)))
    rw [Nat.cast_succ]
    linarith only [hh,hp]

include h0 hx in
theorem target_bound (hi : (network I h).IsInstance)
    (hle : ∑ e, x e ≤ (Fintype.card (Entry I.2.2) : ℝ)) :
    ((approx I).1.sum : ℝ) ≤ target I x := by
  by_contra! hh
  have ha := cumulative I h x h0 hx hi (fuel I) hh
  have hb : energy (scaled I x) (fun _ => 0) < (fuel I : ℝ) :=
    MAP.Approx.initial_bound x (N I) (D I) (Nat.lt_of_succ_le (paid_count I h).le) h0 hle
  exact hb.not_ge ((le_add_of_nonneg_left (energy_nonneg _ _)).trans ha)

include h in
theorem paid_count_real : (Fintype.card (Entry I.2.2) : ℝ) = N I - (1 : ℝ) := by
  rw [← paid_count I h,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]

theorem best_le (n : ℕ) :
    ((step I)^[n] (start I)).2.sum ≤ (start I).2.sum := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_best I _).trans ih

theorem approx_spec (hi : (network I h).IsInstance) :
    let p := approx I
    let y := Face.decode I h p
    p.1.length = I.2.2.length ∧ 0 < p.2 ∧
      (∀ e, 0 ≤ y e) ∧ (network I h).CutBounds y ∧
      ∀ z, (∀ e, 0 ≤ z e) → (network I h).CutBounds z →
      ∑ e, y e ≤ (∑ e, z e) + 1 / (256 * (N I : ℝ) ^ 2) := by
  have inv := run_inv I h hi (fuel I)
  have hg : Good I (approx I).1 := inv.2.1
  have hd : (0 : ℝ) < D I := by exact_mod_cast D_pos I
  have hn : (1 : ℝ) ≤ N I := by exact_mod_cast N_pos I
  have he : Face.decode I h (approx I) = fun e => raw I h (approx I).1 e / D I :=
    decode_eq I h _
  refine ⟨hg.1,D_pos I,?_,inv.2.2,?_⟩
  · intro e
    rw [he]
    exact div_nonneg (raw_nonneg I h _ hg e) hd.le
  intro z hz hcut
  have hy : (D I : ℝ) * (∑ e, Face.decode I h (approx I) e) = ((approx I).1.sum : ℝ) := by
    rw [he,raw_sum I h _ hg.1,mul_sum]
    exact sum_congr rfl fun _ _ => mul_div_cancel₀ _ hd.ne'
  rcases le_total (∑ e, z e) (Fintype.card (Entry I.2.2) : ℝ) with hle|hle
  · apply MAP.Saving.grid_error hn (D := (D I : ℝ)) (by simp [D]) (hle.trans_eq (paid_count_real I h))
    rw [hy]
    exact target_bound I h z hz hcut hi hle
  · have hb : ((approx I).1.sum : ℝ) ≤ ((start I).2.sum : ℝ) :=
      Int.cast_le.mpr (best_le I (fuel I))
    rw [start_cost I h,← hy] at hb
    exact (le_of_mul_le_mul_left hb hd).trans
      (hle.trans (le_add_of_nonneg_right (by positivity)))

end MAP.Backend.Grid
