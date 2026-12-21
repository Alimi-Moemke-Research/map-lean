/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CyclePieces

/-!
# Each active component omits a matching label

If the join contains every matching label of a component, deleting all
its paid labels leaves degree one inside and unchanged degrees outside.
This contradicts inclusion minimality of the join.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (J : Finset (F ⊕ E)) (D : Finset V)

theorem Piece.omitted_pos (h : Piece G J D) (hp : ∀ v, (incidence G.free v).card = 1)
    (hj : Join.IsJoin (ends G) univ J) (ht : Thin G J)
    (hne : (paid G J D).Nonempty) : 1 ≤ omitted G J D := by
  by_contra hb
  unfold omitted at hb
  have he : taken G J D = pairs G D := by
    refine eq_of_subset_of_card_le ?_ (by omega)
    exact fun _ hf => mem_inside.mpr ⟨mem_univ _,(mem_inside.mp hf).2⟩
  let K := J.toLeft.disjSum (J.toRight \ paid G J D)
  have hk : K ⊂ J := by
    refine ⟨disjSum_subset.mpr ⟨Subset.rfl,sdiff_subset⟩,?_⟩
    intro hs
    obtain ⟨e,he⟩ := hne
    have hm : Sum.inr e ∈ J := mem_toRight.mp (mem_inside.mp he).1
    exact (mem_sdiff.mp (inr_mem_disjSum.mp (hs hm))).2 he
  apply ht K hk
  intro v
  unfold K
  rw [split_join,toLeft_disjSum,toRight_disjSum,← inter_sdiff_assoc]
  by_cases hv : v ∈ D
  · have hD : ({v} : Finset V) ∩ D = {v} := inter_eq_left.mpr (singleton_subset_iff.mpr hv)
    have hf := local_cut G.free univ D (by rw [h.free,empty_inter]) {v}
    rw [hD,inter_univ] at hf
    have hf' := local_cut G.free J.toLeft D (by rw [h.free,empty_inter]) {v}
    rw [hD,← taken,he,pairs,← hf] at hf'
    have hP := local_cut G.paid J.toRight D h.closed {v}
    rw [hD,← paid] at hP
    rw [hf',Forest.singleton_cut _ G.free_loopless,hp,hP,
      sdiff_eq_empty_iff_subset.mpr inter_subset_right]
    simp
  · have hd : Disjoint (edgeCut G.paid {v} ∩ J.toRight) (paid G J D) := by
      rw [Forest.singleton_cut _ G.paid_loopless]
      exact disjoint_left.mpr fun e he hpaid =>
        hv ((mem_inside.mp hpaid).2 v (mem_incidence.mp (mem_inter.mp he).1).1)
    rw [sdiff_eq_self_of_disjoint hd,← split_join]
    exact hj v

end MAP.CycleJoin
