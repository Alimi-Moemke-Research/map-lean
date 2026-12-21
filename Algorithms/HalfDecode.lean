/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ScaledWeight
public import MAP.Half
public import MAP.RoundRun
import Mathlib.Tactic.Linarith

/-!
# Decoding the half-integral rounding algorithm

O and H list the paid keys with values one and one half. Only declared
keys matter. If the two lists overlap, decoding gives priority to O,
just as the scaled capacities do. A completed run can therefore be
decoded by looking at its final list O alone.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.EvenCuts

variable (I : Input) (O H : List ℕ)

/-- Interpret the two key lists as coordinates of the input vector. -/
noncomputable def decodeHalf (e : Entry I.2.2) : ℝ :=
  if e.val.1 ∈ O then 1 else if e.val.1 ∈ H then 1 / 2 else 0

theorem decodeHalf_integral : Half.HalfIntegral (decodeHalf I O H) := by
  intro e
  unfold decodeHalf
  split_ifs <;> simp

theorem decodeHalf_ones : selection I.2.2 O = Half.ones (decodeHalf I O H) := by
  ext e
  rw [mem_selection,Half.mem_ones,decodeHalf]
  split_ifs <;> norm_num <;> assumption

theorem decodeHalf_halves (hd : Disjoint (selection I.2.2 O) (selection I.2.2 H)) :
    selection I.2.2 H = Half.halves (decodeHalf I O H) := by
  ext e
  rw [mem_selection,Half.mem_halves,decodeHalf]
  by_cases ho : e.val.1 ∈ O
  · have hn := disjoint_left.mp hd ((mem_selection I.2.2 O (e := e)).mpr ho)
    rw [mem_selection] at hn
    norm_num [ho,hn]
  by_cases hh : e.val.1 ∈ H <;> norm_num [ho,hh]

theorem scaledWeight_decodeHalf :
    scaledWeight I O H = Half.weight (decodeHalf I O H) := by
  funext i
  cases i with
  | inl f => rfl
  | inr e =>
    by_cases ho : e.val.1 ∈ O
    · norm_num [Half.weight,decodeHalf,ho]
    by_cases hh : e.val.1 ∈ H <;> norm_num [Half.weight,decodeHalf,ho,hh]

variable (x : Entry I.2.2 → ℝ)
    (ho : selection I.2.2 O = Half.ones x) (hh : selection I.2.2 H = Half.halves x)

include ho hh in
theorem selections_disjoint : Disjoint (selection I.2.2 O) (selection I.2.2 H) := by
  rw [ho,hh]
  refine disjoint_left.mpr fun e he he' => ?_
  rw [Half.mem_halves,(Half.mem_ones x).mp he] at he'
  norm_num at he'

include ho hh in
theorem decodeHalf_eq (hx : Half.HalfIntegral x) : decodeHalf I O H = x := by
  funext e
  have he : e.val.1 ∈ O ↔ x e = 1 := by rw [← mem_selection,ho,Half.mem_ones]
  have he' : e.val.1 ∈ H ↔ x e = 1 / 2 := by rw [← mem_selection,hh,Half.mem_halves]
  simp only [decodeHalf,he,he']
  rcases hx e with h | h | h <;> norm_num [h]

include ho hh in
theorem scaledWeight_eq (hx : Half.HalfIntegral x) : scaledWeight I O H = Half.weight x := by
  rw [scaledWeight_decodeHalf,decodeHalf_eq I O H x ho hh hx]

/-- With disjoint decoded lists, the odd labels are exactly the keys in H. -/
theorem scaledWeight_candidates (hd : Disjoint (selection I.2.2 O) (selection I.2.2 H)) :
    candidates (scaledWeight I O H) = (selection I.2.2 H).map Function.Embedding.inr := by
  rw [scaledWeight_decodeHalf,Half.candidates_weight,decodeHalf_halves I O H hd]


/-- Membership of the output is equivalent to reaching scaled
capacity two, even before imposing any validity conditions. -/
theorem mem_scaled_ones (e : Entry I.2.2) :
    e ∈ selection I.2.2 O ↔ 2 ≤ scaledWeight I O H (.inr e) := by
  rw [mem_selection,scaledWeight_paid]
  split_ifs <;> simp_all

variable (h : Valid I)

/-- The scaled cut test is exact for the decoded input. -/
theorem decodeHalf_feasible_iff :
    (network I h).LPFeasible (decodeHalf I O H) ↔
      Safe (Half.ends (network I h)) (scaledWeight I O H) 4 := by
  rw [scaledWeight_decodeHalf]
  have hi := decodeHalf_integral I O H
  refine ⟨fun hx => Half.safe _ _ hx hi,?_⟩
  intro hs
  constructor
  · intro e
    rcases hi e with he | he | he <;> norm_num [he]
  intro S hS
  have hc : (4 : ℝ) ≤ cap (Half.ends (network I h)) (Half.weight (decodeHalf I O H)) S :=
    by exact_mod_cast hs S hS
  rw [Half.cap_weight _ _ hi] at hc
  linarith

include ho hh in
theorem scaledWeight_safe (hx : Half.HalfIntegral x) (hfeas : (network I h).LPFeasible x) :
    Safe (Half.ends (network I h)) (scaledWeight I O H) 4 := by
  rw [scaledWeight_eq I O H x ho hh hx]
  exact Half.safe _ _ hfeas hx

/-- An arbitrary encoding of the final capacities suffices. In
particular, the two final lists need not be disjoint. -/
theorem finished_correct (hx : Half.HalfIntegral x)
    (hf : Finished (Half.ends (network I h)) (Half.weight x) (scaledWeight I O H) 4) :
    (network I h).Feasible (selection I.2.2 O) ∧
      (selection I.2.2 O).card ≤ (Half.ones x).card + 2 * (Half.halves x).card / 3 ∧
      3 * ((selection I.2.2 O).card : ℝ) ≤ 4 * (∑ e, x e) - (Half.ones x).card := by
  obtain ⟨D,P,hd,hu,hb,hs,hz⟩ := hf
  have he : selection I.2.2 O = Half.purchase x D P := by
    ext e
    rw [mem_scaled_ones I O H e,Half.purchase_iff,hz]
  rw [hz] at hs
  rw [he]
  exact Half.round_correct _ _ hx hd hu hb hs

/-- A completed run applied to the two lists satisfies the integer
bound in terms of their decoded cardinalities. -/
theorem finished_decodeHalf (O' H' : List ℕ)
    (hd : Disjoint (selection I.2.2 O) (selection I.2.2 H))
    (hf : Finished (Half.ends (network I h)) (scaledWeight I O H) (scaledWeight I O' H') 4) :
    (network I h).Feasible (selection I.2.2 O') ∧
      (selection I.2.2 O').card ≤ (selection I.2.2 O).card + 2 * (selection I.2.2 H).card / 3 ∧
      3 * ((selection I.2.2 O').card : ℝ) ≤
        4 * (∑ e, decodeHalf I O H e) - (selection I.2.2 O).card := by
  rw [scaledWeight_decodeHalf I O H] at hf
  have hc := finished_correct I O' H' _ h (decodeHalf_integral I O H) hf
  rwa [← decodeHalf_ones,← decodeHalf_halves I O H hd] at hc

end MAP.Backend
