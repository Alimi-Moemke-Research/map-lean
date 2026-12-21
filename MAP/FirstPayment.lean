/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LocalTwins
public import MAP.Iteration

/-!
# Paying for a first cycle through a prescribed matched edge

Once the first cycle activates the root, all inactive representatives
are originals. Restrict a perfect matching of the block graph to these
vertices. Since the cycle contains both endpoints of a matched edge,
the number of lost matching edges is strictly less than the number of
activated blocks.
-/

@[expose] public section
namespace MAP.Twins

open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type} [Fintype V] [DecidableEq V]
    {J : SimpleGraph V} [DecidableRel J.Adj] {r b : V} {A : Finset V}

theorem inactive_after_root (hr : r ∈ A) (t : ℕ) :
    (univ.filter fun u => project r t u ∉ A) = (univ \ A).map (orig t) := by
  ext u
  cases u with
  | inl v =>
    change orig t v ∈ _ ↔ orig t v ∈ _
    rw [mem_map',mem_filter,mem_sdiff]
    simp [project,orig]
  | inr i =>
    rw [mem_filter]
    simp [project,hr,mem_map,orig]

/-- Spending one label per activated block on the first cycle still
leaves room to save one link against the three-halves bound. -/
theorem first_payment {M : Finset (Sym2 V)}
    (hm : IsEdgeMatching J M) (hc : matchedFinset M = univ)
    (he : s(r,b) ∈ M) (hr : r ∈ A) (hb : b ∈ A) :
    2 * (A.card + potential (graph J r 1) (univ.filter fun u => project r 1 u ∉ A)
      (Fintype.card V - A.card)) + 2 ≤ 3 * Fintype.card V := by
  rw [inactive_after_root hr]
  obtain ⟨N,hn,hN⟩ := exists_maxOn_of_induce (graph J r 1) ((univ \ A).map (orig 1))
  have hs := lost_saving hm (.inr ⟨r,hr,b,hb,he⟩)
  have hl := edgeMatching_subset hm (sdiff_subset (t := lost M A))
  have hkeep := (matching_map_iff (orig 1) (orig_adj J r 1)).mpr hl
  have hsupport := covered_remainder hc.subset A
  have hle := hn.2.2 _ hkeep (by rw [matched_map]; exact map_subset_map.mpr hsupport)
  rw [card_map] at hle
  have hcount : (M \ lost M A).card + (lost M A).card = M.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have htotal := matchedFinset_card_eq_two_mul hm
  rw [hc,card_univ] at htotal
  have ha := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ] at ha
  rw [potential,card_map,← hN]
  omega

end MAP.Twins
