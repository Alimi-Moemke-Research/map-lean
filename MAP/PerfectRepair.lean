/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
import MAP.EvenCuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Removing repeated purchases in an integral solution

After projecting a solution of a split instance, a paid label may occur
several times. Every new deficient cut has exactly one positive crossing
label. Its second copy pays for a different label crossing the cut.
-/

@[expose] public section
namespace MAP.Network

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E)

private theorem xor_label {I : Type} [Fintype I] (ends : I → Sym2 V)
    (S T : Finset V) (e : I) :
    e ∈ edgeCut ends ((S \ T) ∪ (T \ S)) ↔
      ¬ (e ∈ edgeCut ends S ↔ e ∈ edgeCut ends T) := by
  obtain ⟨a,b,he⟩ : ∃ a b, ends e = s(a,b) := by
    obtain ⟨a,b⟩ := ends e
    exact ⟨a,b,rfl⟩
  simp only [EvenCuts.mem_cut_of_eq he,mem_union,mem_sdiff]
  grind

/-- An integral feasible multiset can be replaced by a feasible subset
of the original labels without increasing its cardinality. -/
theorem integer_repair (hall : G.Feasible univ) (x : E → ℕ)
    (hx : ∀ S : Finset V, IsNonTrivialCut S →
      2 ≤ (edgeCut G.free S).card + ∑ e ∈ edgeCut G.paid S, x e) :
    ∃ P : Finset E, G.Feasible P ∧ P.card ≤ ∑ e, x e := by
  classical
  let P := univ.filter (fun e => 0 < x e)
  let B := univ.filter (fun e => 2 ≤ x e)
  have cost : P.card + B.card ≤ ∑ e, x e := by
    unfold P B
    have count (p : E → Prop) [DecidablePred p] : (univ.filter p).card = ∑ i, if p i then 1 else 0 := by
      rw [← sum_filter]; simp
    rw [count,count,← sum_add_distrib]
    apply sum_le_sum
    intro e _
    split_ifs <;> omega
  have pos (T : Finset E) : ∑ e ∈ T, x e = ∑ e ∈ T ∩ P, x e := by
    symm
    apply sum_subset inter_subset_left
    intro e he he'
    simp [P,he] at he'
    exact he'
  let bad (e : E) (S : Finset V) :=
    IsNonTrivialCut S ∧ edgeCut G.free S = ∅ ∧ edgeCut G.paid S ∩ P = {e}
  have same {e : E} {S T : Finset V} (hs : bad e S) (ht : bad e T) :
      edgeCut G.paid S = edgeCut G.paid T := by
    let U := (S \ T) ∪ (T \ S)
    have hf : edgeCut G.free U = ∅ := by
      ext f
      simp [U,xor_label,hs.2.1,ht.2.1]
    have hp : edgeCut G.paid U ∩ P = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨hu,hm⟩ := mem_inter.mp hi
      apply (xor_label _ S T _).mp hu
      have hh := congrArg (fun A : Finset E => i ∈ A) (hs.2.2.trans ht.2.2.symm)
      simpa [hm] using iff_of_eq hh
    ext i
    by_contra h
    obtain ⟨a,ha,b,hb,_⟩ := mem_edgeCut.mp ((xor_label G.paid S T i).mpr h)
    have hw := hx U ⟨⟨a,ha⟩,fun h => mem_compl.mp hb (show b ∈ U from h.symm ▸ mem_univ b)⟩
    rw [pos,hf,hp] at hw
    simp at hw
  have replace (e : E) : ∃ f : E, ∀ S, bad e S → f ∈ edgeCut G.paid S ∧ f ≠ e := by
    by_cases h : ∃ S, bad e S
    · obtain ⟨S,hs⟩ := h
      have hs' := hall S hs.1
      rw [hs.2.1,card_empty,zero_add,inter_univ] at hs'
      obtain ⟨f,hf,hne⟩ := exists_mem_ne hs' e
      exact ⟨f,fun T ht => ⟨same hs ht ▸ hf,hne⟩⟩
    · exact ⟨e,fun S hs => (h ⟨S,hs⟩).elim⟩
  choose f hf using replace
  refine ⟨P ∪ B.image f,?_,(card_union_le _ _).trans
    ((Nat.add_le_add_left card_image_le _).trans cost)⟩
  intro S hs
  have h := hx S hs
  rw [pos] at h
  have hle := card_le_card (inter_subset_inter_left (show P ⊆ P ∪ B.image f from subset_union_left))
    (s := edgeCut G.paid S ∩ P)
  by_cases hem : edgeCut G.paid S ∩ P = ∅
  · rw [hem,sum_empty] at h
    omega
  have hne := card_pos.mpr (ne_empty_iff_nonempty.mp hem)
  by_cases ok : 2 ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ P).card
  · omega
  obtain ⟨e,he⟩ := card_eq_one.mp (show (edgeCut G.paid S ∩ P).card = 1 by omega)
  have hz : edgeCut G.free S = ∅ := card_eq_zero.mp (by omega)
  rw [hz,card_empty,he,sum_singleton,zero_add] at h
  obtain ⟨hfe,hne'⟩ := hf e S ⟨hs,hz,he⟩
  have he' := mem_inter.mp (show e ∈ edgeCut G.paid S ∩ P by simp [he])
  have htwo : 1 < (edgeCut G.paid S ∩ (P ∪ B.image f)).card :=
    one_lt_card.mpr ⟨f e,mem_inter.mpr ⟨hfe,mem_union_right _
      (mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,h⟩))⟩,
      e,mem_inter.mpr ⟨he'.1,mem_union_left _ he'.2⟩,hne'⟩
  omega

end MAP.Network
