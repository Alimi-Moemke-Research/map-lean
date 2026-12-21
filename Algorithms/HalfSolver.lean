/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HalfLoop
public import HalfDecode
public import CapacityGraph
public import MAP.HalfBound

/-!
# Theorem 1.3. Polynomial rounding of a supplied half-integral vector

The two lists after the graph give the keys of the one-links and
half-links, respectively. All other paid labels have value zero. No
matching condition is imposed on the mandatory edges.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.EvenCuts Cslib.Complexity Turing.MultiTapeTM

abbrev RoundingInput := Input × HalfState
abbrev encRoundingInput := encProd encInput encHalfState

def roundHalf (x : RoundingInput) : List ℕ := (halfRun scaledTest x.1 x.2).1

theorem roundHalf_polytime :
    ComputableInPolyTime roundHalf encRoundingInput encNames :=
  (halfRun_polytime scaledTest scaledTest_polytime).fst'

theorem roundHalf_sublist (I : Input) (O H : List ℕ) :
    (roundHalf (I,O,H)).Sublist (I.2.2.map Prod.fst) :=
  (halfRun_sublist scaledTest I (O,H) I.2.2.length).1

theorem half_representation (I : Input) (h : Valid I) (x : Entry I.2.2 → ℝ)
    (hx : Half.HalfIntegral x) :
    ∃ O H, selection I.2.2 O = Half.ones x ∧ selection I.2.2 H = Half.halves x ∧
      cleanHalf I (O,H) ∧ decodeHalf I O H = x := by
  obtain ⟨O,_,_,ho⟩ := selection_surjective h.2 (Half.ones x)
  obtain ⟨H,_,_,hh⟩ := selection_surjective h.2 (Half.halves x)
  exact ⟨O,H,ho,hh,selections_disjoint I O H x ho hh,decodeHalf_eq I O H x ho hh hx⟩

/-- Theorem 1.3. The length bound counts the actual keys in the output.
Validity of the input tables only requires declared, distinct endpoints
and distinct keys within each of the two tables. -/
theorem half_integral_polytime :
    ComputableInPolyTime roundHalf encRoundingInput encNames ∧
    ∀ (I : Input) (h : Valid I) (O H : List ℕ) (x : Entry I.2.2 → ℝ),
      (network I h).LPFeasible x → Half.HalfIntegral x →
      selection I.2.2 O = Half.ones x → selection I.2.2 H = Half.halves x →
      let ys := roundHalf (I,O,H)
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).Feasible (selection I.2.2 ys) ∧
      ys.length ≤ (Half.ones x).card + 2 * (Half.halves x).card / 3 ∧
      3 * (ys.length : ℝ) ≤ 4 * (∑ e, x e) - (Half.ones x).card := by
  refine ⟨roundHalf_polytime,?_⟩
  intro I h O H x hfeas hx ho hh
  have hc : cleanHalf I (O,H) := selections_disjoint I O H x ho hh
  have he : stateWeight I (O,H) = Half.weight x := scaledWeight_eq I O H x ho hh hx
  have hs : Safe (Half.ends (network I h)) (stateWeight I (O,H)) 4 := by
    rw [he]
    exact Half.safe _ x hfeas hx
  have ht : CheckSpec scaledTest := fun I O H h hd => scaledTest_spec I O H h hd
  have hf := halfRun_spec scaledTest I (O,H) h ht hc hs
  rw [he] at hf
  have res := finished_correct I (roundHalf (I,O,H)) (halfRun scaledTest I (O,H)).2 x h hx hf
  have sub := roundHalf_sublist I O H
  have hn := h.2.1.sublist sub
  have hk : ∀ i ∈ roundHalf (I,O,H), i ∈ I.2.2.map Prod.fst := fun _ hi => sub.subset hi
  rw [selection_card h.2 hn hk] at res
  exact ⟨hn,hk,res⟩

end MAP.Backend
