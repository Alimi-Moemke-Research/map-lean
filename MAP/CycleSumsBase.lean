/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CyclePieces
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Partitioning matching and join labels by component

Every label in a set closed under the component partition lies in one
component. In particular we may add up the matching sizes, the retained
free labels, and any weights on the paid labels of the join.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph MAP.BridgeRank

variable {V F E I : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (J : Finset (F ⊕ E))

omit [DecidableEq F] in
theorem inside_disjoint (p : I → Sym2 V) (L : Finset I) :
    (↑(univ : Finset (cls G J)) : Set (cls G J)).PairwiseDisjoint
      (fun i => inside p L (vertices G J i)) := by
  intro i _ j _ hn
  apply disjoint_left.mpr
  intro e hi hj
  obtain ⟨v,hv⟩ : ∃ v, v ∈ p e := by
    obtain ⟨a,b⟩ := p e
    exact ⟨a,Sym2.mem_mk_left ..⟩
  exact disjoint_left.mp (vertices_disjoint G J hn) ((mem_inside.mp hi).2 v hv)
    ((mem_inside.mp hj).2 v hv)

omit [DecidableEq F] in
theorem inside_union [Fintype I] [DecidableEq I] (p : I → Sym2 V) (L : Finset I)
    (hc : ∀ i, edgeCut p (vertices G J i) ∩ L = ∅) :
    univ.biUnion (fun i : cls G J => inside p L (vertices G J i)) = L := by
  ext e
  constructor
  · intro h
    obtain ⟨_,_,he⟩ := mem_biUnion.mp h
    exact (mem_inside.mp he).1
  intro he
  obtain ⟨a,b,hab⟩ : ∃ a b, p e = s(a,b) := by
    obtain ⟨a,b⟩ := p e
    exact ⟨a,b,rfl⟩
  let i := part G J.toRight a
  have ha : a ∈ vertices G J i := (in_shore _ _ _ _).mpr rfl
  have hb : b ∈ vertices G J i := by
    by_contra hn
    have hh := mem_inter.mpr ⟨(EvenCuts.mem_cut_of_eq hab).mpr (.inl ⟨ha,hn⟩),he⟩
    rw [hc i] at hh
    exact notMem_empty _ hh
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_inside.mpr ⟨he,?_⟩⟩
  intro v hv
  rw [hab,Sym2.mem_iff] at hv
  rcases hv with rfl | rfl <;> assumption

theorem sum_pairs :
    (∑ i : cls G J, (pairs G (vertices G J i)).card) = Fintype.card F := by
  unfold pairs
  rw [← card_biUnion (inside_disjoint G J G.free univ),
    inside_union G J G.free univ (by intro i; rw [(piece G J i).free,empty_inter]),card_univ]

theorem sum_taken :
    (∑ i : cls G J, (taken G J (vertices G J i)).card) = J.toLeft.card := by
  unfold taken
  rw [← card_biUnion (inside_disjoint G J G.free J.toLeft),
    inside_union G J G.free J.toLeft (by intro i; rw [(piece G J i).free,empty_inter])]

omit [DecidableEq F] in
theorem sum_paid :
    (∑ i : cls G J, (paid G J (vertices G J i)).card) = J.toRight.card := by
  unfold paid
  rw [← card_biUnion (inside_disjoint G J G.paid J.toRight),
    inside_union G J G.paid J.toRight (fun i => (piece G J i).closed)]

omit [DecidableEq F] in
theorem sum_paid_mass (z : E → ℝ) :
    (∑ i : cls G J, ∑ e ∈ paid G J (vertices G J i), z e) = ∑ e ∈ J.toRight, z e := by
  unfold paid
  rw [← sum_biUnion (inside_disjoint G J G.paid J.toRight),
    inside_union G J G.paid J.toRight (fun i => (piece G J i).closed)]

theorem sum_omitted :
    (∑ i : cls G J, omitted G J (vertices G J i)) = Fintype.card F - J.toLeft.card := by
  have he (i : cls G J) : omitted G J (vertices G J i) + (taken G J (vertices G J i)).card =
      (pairs G (vertices G J i)).card := by
    unfold omitted
    apply Nat.sub_add_cancel
    apply card_le_card
    intro f hf
    exact mem_inside.mpr ⟨mem_univ _,(mem_inside.mp hf).2⟩
  have hs := sum_congr (s₁ := univ) rfl (fun i _ => he i)
  rw [sum_add_distrib,sum_taken,sum_pairs] at hs
  omega

end MAP.CycleJoin
