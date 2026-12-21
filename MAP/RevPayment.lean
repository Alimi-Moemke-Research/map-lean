/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevContacts
public import MAP.RevExchangeAllowed

/-!
# Paying for a path between contact classes

The exchange argument and the choice of representatives apply to any
separated part of the inactive graph. Only the newly activated set must
be connected.
-/

@[expose] public section
namespace MAP.Revised

open Finset SimpleGraph MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {C S : Finset V}

/-- The partition in Lemma 4.4 pays in the entire inactive graph.
It suffices to supply contacts for actual exits to the active set.
Vertices in the other inactive components have no edge to C. -/
theorem paying_partition {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
    (fc : IsFactorCritical G) (hC : C ⊆ S)
    (sep : ∀ x ∈ C, ∀ y ∈ S \ C, ¬ G.Adj x y)
    (B : I → Finset (C : Set V))
    (hne : ∀ c, (B c).Nonempty)
    (contacts : ∀ v : (C : Set V), ∀ w ∉ S, G.Adj v.val w → ∃ c, v ∈ B c) :
    ∃ T : Finset I, T.Nonempty ∧ T ≠ univ ∧
      ∀ a ∈ T, ∀ b ∉ T, ∀ R : Finset (C : Set V), B a ⊆ R → B b ⊆ R →
        ((G.induce (C : Set V)).induce (R : Set (C : Set V))).Connected →
          ∀ n t : ℕ, t ≤ n →
            potential G (S \ R.map (incl C)) (n - t) + (t + 1) ≤ potential G S n := by
  have hex : ∀ v w, w ∉ univ.map (incl C) → G.Adj (incl C v) w → ∃ c, v ∈ B c := by
    intro v w hw hvw
    rw [map_incl_univ] at hw
    exact contacts v w (fun h => sep _ v.property w (mem_sdiff.mpr ⟨h,hw⟩) hvw) hvw
  obtain ⟨T,ht,hne',hsave⟩ :=
    contact_partition (J := G.induce (C : Set V)) (incl C) (fun _ _ h => h) fc
      (fun _ hi => MAP.RevExchange.allowed_edges_of_nonexposable hi) B hne hex
  refine ⟨T,ht,hne',?_⟩
  intro a ha b hb R hA hB hconn n t ht'
  exact potential_drop hC sep (hsave a ha b hb R hA hB hconn) rfl ht'

end MAP.Revised
