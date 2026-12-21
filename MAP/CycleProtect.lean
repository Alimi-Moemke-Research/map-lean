/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CyclePieces

/-!
# A bridge of a kept component must be a matching label in the join

The join and the matching cross each cut with the same parity. On a
cut avoiding their common labels, a single crossing cannot occur.
-/

@[expose] public section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]

theorem Piece.protect (G : Network V F E) (J : Finset (F ⊕ E)) (D : Finset V)
    (h : Piece G J D) (hp : ∀ v, (incidence G.free v).card = 1)
    (hj : Join.IsJoin (ends G) univ J)
    (T : Finset V) (ht : (edgeCut G.free T).card + (edgeCut G.paid T ∩ paid G J D).card < 2)
    (hd : Disjoint (edgeCut G.free T) (taken G J D)) :
    ∀ u ∈ D, ∀ v ∈ D, u ∈ T ↔ v ∈ T := by
  have hx := h.local_join G J D hj T
  rw [disjoint_iff_inter_eq_empty.mp hd,card_empty,zero_add] at hx
  have hy := parity G hp (T ∩ D)
  have he : edgeCut G.free (T ∩ D) ⊆ edgeCut G.free T := by
    have hh := local_cut G.free univ D (by rw [h.free,empty_inter]) T
    rw [inter_univ] at hh
    rw [hh]
    exact inter_subset_left
  have hle := card_le_card he
  have hf : edgeCut G.free (T ∩ D) = ∅ := card_eq_zero.mp (by omega)
  have hq : edgeCut G.paid (T ∩ D) ∩ J.toRight = ∅ := by
    rw [local_cut _ _ D h.closed]
    change edgeCut G.paid T ∩ paid G J D = ∅
    exact card_eq_zero.mp (by omega)
  intro u hu v hv
  simpa only [mem_inter,hu,hv,and_true] using h.connected _ hf hq u hu v hv

end MAP.CycleJoin
