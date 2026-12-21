/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevEarProject
import Mathlib.Tactic.Linarith

/-!
# The minimum number of even ears and the minimum number of copies

On the doubled adjacency graph it suffices to record nontrivial ears.
The rooted minimum equals the minimum size of an expansion, independently
of the root. Both directions are proved here for the actual graphs.
-/

@[expose] public section
namespace MAP.RevEar

open Finset MAP.Twins Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r : V} {n : ℕ}

/-- The vertex set keeps the entire left summand and only the selected
part of the right summand. In particular we can never copy a block twice. -/
abbrev Reps (D : Finset V) := ↥((univ : Finset V).disjSum D)

abbrev onReps (G : SimpleGraph V) (D : Finset V) : SimpleGraph (Reps D) :=
  (graph G).induce (↑((univ : Finset V).disjSum D) : Set (V ⊕ V))

abbrev owner (D : Finset V) (a : Reps D) := project a.val

omit [DecidableEq V] in
theorem onto (D : Finset V) : Function.Surjective (owner D) :=
  fun b => ⟨⟨Sum.inl b,inl_mem_disjSum.mpr (mem_univ _)⟩,rfl⟩

omit [DecidableEq V] in
theorem adjacent (G : SimpleGraph V) (D : Finset V) (x y : Reps D) :
    (onReps G D).Adj x y ↔ x ≠ y ∧
      (owner D x = owner D y ∨ G.Adj (owner D x) (owner D y)) :=
  and_congr_left' (not_congr Subtype.val_inj)

omit [DecidableEq V] in
theorem order (D : Finset V) : Fintype.card (Reps D) = Fintype.card V + D.card := by
  rw [Fintype.card_coe, card_disjSum, card_univ]

theorem Decomp.expandable (h : Decomp G r univ n) : Expandable G univ n := by
  obtain ⟨D,_,_,hd,hk⟩ := h.critical
  refine ⟨Reps D,inferInstance,inferInstance,onReps G D,inferInstance,owner D,hk,
    image_univ_of_surjective (onto D),adjacent G D,?_⟩
  rw [order,card_univ,hd]

/-- Every natural-number threshold gives the same answer to the two
decision questions. This includes graphs on just one vertex. -/
theorem threshold (r : V) :
    Expandable G univ n ↔ ∃ k ≤ n, Decomp G r univ k := by
  constructor
  · exact fun h => of_expandable h r
  rintro ⟨k,hk,h⟩
  obtain ⟨U,fin,dec,K,rel,π,hc,hs,hadj,hsize⟩ := h.expandable
  exact ⟨U,fin,dec,K,rel,π,hc,hs,hadj,by omega⟩

/-- Minimality among decompositions with *any* starting vertex. -/
def Minimum (G : SimpleGraph V) (r : V) (n : ℕ) : Prop :=
  Decomp G r univ n ∧ ∀ (s : V) (k : ℕ), Decomp G s univ k → n ≤ k

theorem minimum_iff (r : V) :
    Minimum G r n ↔ Expandable G univ n ∧ ∀ k, Expandable G univ k → n ≤ k := by
  constructor
  · intro h
    refine ⟨h.1.expandable,fun k hk => ?_⟩
    obtain ⟨j,hj,hdec⟩ := of_expandable hk r
    exact (h.2 r j hdec).trans hj
  rintro ⟨h,lo⟩
  obtain ⟨k,hk,hdec⟩ := of_expandable h r
  have he := hk.antisymm (lo k hdec.expandable)
  exact ⟨he ▸ hdec,fun s j hj => lo j hj.expandable⟩

/-- A single expansion with a weight-independent budget yields a
minimum decomposition and the same cut bound for every rooting. -/
theorem minimum_of_budget (r : V) (h : Expandable G univ n) (hb : Budget G n) :
    ∃ k, Minimum G r k ∧ Budget G k := by
  classical
  have ex : ∃ k, Expandable G univ k := ⟨n,h⟩
  have hk := Nat.find_min' ex h
  refine ⟨Nat.find ex,(minimum_iff r).mpr ⟨Nat.find_spec ex,fun _ => Nat.find_min' ex⟩,
    (Nat.add_le_add_right hk 1).trans hb.1,fun w hw hc => ?_⟩
  exact (Nat.cast_le.mpr hk).trans (hb.2 w hw hc)

end MAP.RevEar
