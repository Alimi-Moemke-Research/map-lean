/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EvenRounding
public import MAP.Half
import Mathlib.Tactic.Linarith

/-!
# Rounding half-integral vectors at a uniform cut requirement

For even demand, scaling by two puts the demand in the range of Lemma 8.1.
At arbitrary demand, one can omit any one half-link while keeping the other
positive links. These bounds count labels, including parallel copies separately.
-/

@[expose] public section
namespace MAP

open Finset Cslib.Multigraph Cslib.WeightedCut

namespace Network

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] (G : Network V F E)

/-- The boxed cut relaxation, with the same integer requirement on every cut. -/
def UniformLP (q : ℕ) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ ∀ S : Finset V, IsNonTrivialCut S →
    (q : ℝ) ≤ ((edgeCut G.free S).card : ℝ) + ∑ e ∈ edgeCut G.paid S, x e

/-- All mandatory labels are present, as are the purchased labels in Q. -/
def UniformFeasible [DecidableEq E] (q : ℕ) (Q : Finset E) : Prop :=
  ∀ S : Finset V, IsNonTrivialCut S →
    q ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ Q).card

@[simp] theorem uniformLP_two (x : E → ℝ) :
    G.UniformLP 2 x ↔ G.LPFeasible x := by
  simp only [UniformLP, LPFeasible, CutBounds, Nat.cast_ofNat]

@[simp] theorem uniformFeasible_two [DecidableEq E] (Q : Finset E) :
    G.UniformFeasible 2 Q ↔ G.Feasible Q := Iff.rfl

end Network

namespace Half

open EvenCuts

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] (G : Network V F E) (x : E → ℝ) {q : ℕ}

theorem uniform_safe (hx : G.UniformLP q x) (hh : HalfIntegral x) :
    Safe (ends G) (weight x) (2 * q) := by
  intro S hS
  have h : (2 : ℝ) * q ≤ cap (ends G) (weight x) S := by
    rw [cap_weight G x hh]
    linarith only [hx.2 S hS]
  exact_mod_cast h

variable [DecidableEq F] [DecidableEq E]

/-- Every even demand admits the same integer and real cost bounds as demand two. -/
theorem uniform_even_bound (hq : 2 ∣ q) (hx : G.UniformLP q x) (hh : HalfIntegral x) :
    ∃ Q : Finset E, G.UniformFeasible q Q ∧
      Q.card ≤ (ones x).card + 2 * (halves x).card / 3 ∧
      3 * (Q.card : ℝ) ≤ 4 * (∑ e, x e) - (ones x).card := by
  obtain ⟨D,P,hd,hu,hb,hs⟩ :=
    round_even (uniform_safe G x hx hh) (by omega)
  have hc := purchase_bound x hd hu hb
  refine ⟨purchase x D P, ?_, hc, real_bound x hh hc⟩
  intro S hS
  have h := hs S hS
  rw [cap_purchase G x hd hu] at h
  omega

/-- After discarding at most one half-link, keeping all other positive links
meets every cut requirement. The doubled capacity can drop by at most one,
and the final doubled capacity is even. -/
theorem uniform_discard (hx : G.UniformLP q x) (hh : HalfIntegral x)
    (R : Finset E) (hr : R ⊆ halves x) (hr1 : R.card ≤ 1) :
    G.UniformFeasible q (ones x ∪ (halves x \ R)) := by
  let D := R.map (Function.Embedding.inr (α := F))
  let P := candidates (weight (F := F) x) \ D
  have hd : D ⊆ candidates (weight (F := F) x) := by
    rw [candidates_weight]
    exact map_subset_map.mpr hr
  have hdis : Disjoint D P := disjoint_sdiff_self_right
  have hu : D ∪ P = candidates (weight x) := union_sdiff_of_subset hd
  have hQ : purchase x D P = ones x ∪ (halves x \ R) := by
    ext e
    rw [mem_purchase x hdis hu,mem_union,mem_sdiff,paid_candidate,mem_sdiff,mem_halves,
      ← Function.Embedding.inr_apply,mem_map']
  rw [← hQ]
  intro S hS
  have h := cap_change (ends G) (weight x) D P hd hdis S
  rw [cap_purchase G x hdis hu] at h
  have hm := uniform_safe G x hx hh S hS
  have hs : (edgeCut (ends G) S ∩ D).card ≤ 1 :=
    (card_le_card inter_subset_right).trans (by simpa [D] using hr1)
  omega

/-- The upper bound valid in particular for odd demand. If any half-link
occurs, this saves one link over purchasing the entire positive support. -/
theorem uniform_support_bound (hx : G.UniformLP q x) (hh : HalfIntegral x) :
    ∃ Q : Finset E, G.UniformFeasible q Q ∧
      Q.card = (ones x).card + ((halves x).card - 1) ∧
      (Q.card : ℝ) ≤ 2 * (∑ e, x e) - (ones x).card := by
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq (s := halves x)
    (min_le_left (halves x).card 1)
  have hdis : Disjoint (ones x) (halves x \ R) := by
    refine disjoint_left.mpr fun e he he' => ?_
    have h := (mem_ones x).mp he
    have h' := (mem_halves x).mp (mem_sdiff.mp he').1
    linarith only [h,h']
  have hcard : (ones x ∪ (halves x \ R)).card = (ones x).card + ((halves x).card - 1) := by
    rw [card_union_of_disjoint hdis,card_sdiff_of_subset hr,hc]
    omega
  refine ⟨_, uniform_discard G x hx hh R hr (by omega), hcard, ?_⟩
  rw [hcard,Nat.cast_add,sum_values x hh]
  have h : (((halves x).card - 1 : ℕ) : ℝ) ≤ (halves x).card := by
    exact_mod_cast Nat.sub_le (halves x).card 1
  linarith only [h]

end Half
end MAP
