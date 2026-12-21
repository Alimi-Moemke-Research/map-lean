/- SPDX-License-Identifier: Apache-2.0 -/
module

public import HalfSolver
public import MAP.UniformHalf
import Mathlib.Tactic.Linarith

/-!
# Polynomial-time rounding for odd uniform demand

List the half-links in table order, omit the first if present, and
return the remaining keys together with the unit links. This rule
works for every demand and does not need the demand as input.
-/

@[expose] public section
namespace MAP.Backend

open Finset Cslib.Complexity Turing.MultiTapeTM

def roundDiscard (d : RoundingInput) : List ℕ :=
  listedKeys d.1.2.2 (d.2.1 ++ (listedKeys d.1.2.2 d.2.2).tail)

theorem roundDiscard_polytime :
    ComputableInPolyTime roundDiscard encRoundingInput encNames := by
  unfold roundDiscard
  fun_prop

theorem uniform_discard_polytime :
    ComputableInPolyTime roundDiscard encRoundingInput encNames ∧
    ∀ (I : Input) (h : Valid I) (O H : List ℕ) (q : ℕ) (x : Entry I.2.2 → ℝ),
      (network I h).UniformLP q x → Half.HalfIntegral x →
      selection I.2.2 O = Half.ones x → selection I.2.2 H = Half.halves x →
      let ys := roundDiscard (I,O,H)
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).UniformFeasible q (selection I.2.2 ys) ∧
      ys.length = (Half.ones x).card + ((Half.halves x).card - 1) ∧
      (ys.length : ℝ) ≤ 2 * (∑ e, x e) - (Half.ones x).card := by
  refine ⟨roundDiscard_polytime,?_⟩
  intro I h O H q x hf hx ho hh
  let L := listedKeys I.2.2 H
  let K := selection I.2.2 L.tail
  have hl : selection I.2.2 L = Half.halves x := by rw [selection_listedKeys,hh]
  have hs : K ⊆ Half.halves x := by
    rw [← hl]
    intro e he
    exact (mem_selection _ _).mpr (List.mem_of_mem_tail ((mem_selection _ _).mp he))
  have hs' : L.Sublist (I.2.2.map Prod.fst) := listedKeys_sublist _ _
  have hn := h.2.1.sublist hs'
  have hL : (Half.halves x).card = L.length := by
    rw [← hl]
    exact selection_card h.2 hn (fun _ hi => hs'.subset hi)
  have hc : K.card = (Half.halves x).card - 1 := by
    rw [hL,← List.length_tail]
    exact selection_card h.2 hn.tail (fun _ hi => hs'.subset (List.mem_of_mem_tail hi))
  have hd : Disjoint (Half.ones x) K := by
    refine disjoint_left.mpr fun e he he' => ?_
    linarith only [(Half.mem_ones x).mp he,(Half.mem_halves x).mp (hs he')]
  let ys := roundDiscard (I,O,H)
  have hy : ys.Sublist (I.2.2.map Prod.fst) := listedKeys_sublist _ _
  have he : selection I.2.2 ys = Half.ones x ∪ K := by
    unfold ys roundDiscard
    rw [selection_listedKeys,selection_append,ho]
  have hyc : ys.length = (Half.ones x).card + ((Half.halves x).card - 1) := by
    rw [← selection_card h.2 (h.2.1.sublist hy) (fun _ hi => hy.subset hi),he,
      card_union_of_disjoint hd,hc]
  refine ⟨h.2.1.sublist hy,fun _ hi => hy.subset hi,?_,hyc,?_⟩
  · have hh' := Half.uniform_discard (network I h) x hf hx (Half.halves x \ K)
      sdiff_subset (by rw [card_sdiff_of_subset hs,hc]; omega)
    rw [Finset.sdiff_sdiff_eq_self hs] at hh'
    rw [he]
    exact hh'
  · change (ys.length : ℝ) ≤ _
    rw [hyc,Nat.cast_add,Half.sum_values x hx]
    have hle : (((Half.halves x).card - 1 : ℕ) : ℝ) ≤ (Half.halves x).card :=
      Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith only [hle]

end MAP.Backend
