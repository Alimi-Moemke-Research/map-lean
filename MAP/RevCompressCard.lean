/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Recursion
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Parity and order under compression

Each confined component has odd order. Adding the local copy cost
therefore gives an odd total on the piece. Compression saves that cost
from the copy budget while retaining every representative outside it.
-/

@[expose] public section
namespace MAP.Twins

open Finset Cslib.Combinatorics.HamiltonianAndGallai

variable {V U : Type} [Fintype V] [DecidableEq V]

/-- Each component contributes an odd number of vertices. The separator
and its new copies together contribute one more than the component count. -/
theorem Piece.odd_cost {G : SimpleGraph V} [DecidableRel G.Adj] (P : Piece G) :
    Odd (P.X.card + P.cost) := by
  have hd : Disjoint P.F (P.H.biUnion id) :=
    (disjoint_biUnion_right ..).mpr P.H_disjoint
  have hsum : (P.H.biUnion id).card = 2 * (∑ K ∈ P.H, K.card / 2) + P.H.card := by
    rw [card_biUnion P.H_pairwise,mul_sum]
    calc
      _ = ∑ K ∈ P.H, (2 * (K.card / 2) + 1) := by
        refine sum_congr rfl fun K hK => ?_
        obtain ⟨v,hv⟩ := P.H_nonempty K hK
        obtain ⟨M,hm,hcov⟩ := P.critical K (P.H_subset hK) v hv
        have h := card_erase_add_one hv
        rw [← hcov,matchedFinset_card_eq_two_mul hm] at h
        simp only [id_eq]
        omega
      _ = _ := by simp [sum_add_distrib]
  have hsize : P.F.card ≤ P.H.card := P.minimal.large
  refine ⟨(∑ K ∈ P.H, K.card / 2) + P.H.card,?_⟩
  rw [Piece.X,card_union_of_disjoint hd,hsum,Piece.cost]
  omega

variable [Fintype U] [DecidableEq U]

/-- If the fibres over X already use at least c copies, compression
leaves at most n − c copies over the contracted graph. -/
theorem compress_card {π : U → V} {R : Finset U} {X : Finset V} {n c : ℕ}
    (hπ : Function.Surjective π) (hR : ∀ u, u ∈ R ↔ π u ∈ X)
    (hsize : Fintype.card U ≤ Fintype.card V + n) (hmin : X.card + c ≤ R.card) :
    c ≤ n ∧ Rᶜ.card + (R.card - X.card - c + 1) ≤ Fintype.card (Mass.Quotient X) + (n - c) := by
  have sub : Xᶜ ⊆ Rᶜ.image π := by
    intro v hv
    obtain ⟨u,rfl⟩ := hπ v
    exact mem_image.mpr ⟨u,mem_compl.mpr (fun h => mem_compl.mp hv ((hR u).mp h)),rfl⟩
  have hle : Xᶜ.card ≤ Rᶜ.card := (card_le_card sub).trans card_image_le
  have := card_compl_add_card X
  have := card_compl_add_card R
  have := Mass.card_quotient X
  omega

end MAP.Twins
