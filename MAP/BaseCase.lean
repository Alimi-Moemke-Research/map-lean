/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! # Exact optimum on a two-vertex network -/

@[expose] public section
namespace MAP.Network

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E]

/-- Every loopless label crosses each nontrivial shore on two vertices. -/
theorem cut_two {I : Type} [Fintype I] (ends : I → Sym2 V)
    (hloop : ∀ i, ¬ (ends i).IsDiag) (hV : Fintype.card V = 2)
    {S : Finset V} (hS : IsNonTrivialCut S) : edgeCut ends S = univ := by
  have hc := (isNonTrivialCut_iff_card _).mp hS
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  apply eq_univ_of_forall
  intro i
  obtain ⟨a,b,hab⟩ : ∃ a b, ends i = s(a,b) := by
    obtain ⟨a,b⟩ := ends i
    exact ⟨a,b,rfl⟩
  have hne : a ≠ b := by simpa [hab, Sym2.mk_isDiag_iff] using hloop i
  have hall : ({a,b} : Finset V) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, hV, card_pair hne])
  have hv : v ∈ ({a,b} : Finset V) := hall.symm ▸ mem_univ v
  rw [mem_edgeCut]
  rcases mem_insert.mp hv with h | h
  · subst v
    exact ⟨a, by simp, b, by simp [Ne.symm hne], hab⟩
  · have := mem_singleton.mp h
    subst v
    exact ⟨b, by simp, a, by simp [hne], hab.trans (Sym2.eq_swap)⟩

/-- This covers a single genuine block and the case of two unmatched vertices.
In fact no matching hypothesis is needed, and the LP bound has factor one. -/
theorem two_vertices (G : Network V F E) (hV : Fintype.card V = 2)
    (hfull : G.Feasible univ) :
    ∃ P : Finset E, P.card = 2 - Fintype.card F ∧ G.GoodOutput P ∧
      ∀ x : E → ℝ, G.LPFeasible x → (P.card : ℝ) ≤ ∑ e, x e := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hs := isNonTrivialCut_singleton hV.ge v
  have hn := hfull _ hs
  rw [cut_two G.free G.free_loopless hV hs, cut_two G.paid G.paid_loopless hV hs,
    univ_inter, card_univ] at hn
  obtain ⟨P,_,hp⟩ := exists_subset_card_eq
    (show 2 - Fintype.card F ≤ (univ : Finset E).card by omega)
  have feasible : G.Feasible P := by
    intro S hS
    rw [cut_two G.free G.free_loopless hV hS, cut_two G.paid G.paid_loopless hV hS,
      card_univ, univ_inter, hp]
    omega
  have best : ∀ x : E → ℝ, G.LPFeasible x → (P.card : ℝ) ≤ ∑ e, x e := by
    intro x hx
    by_cases h : Fintype.card F ≤ 2
    · have hdeg := G.degree_bound hV.ge hx.2
      rw [hV] at hdeg
      rw [hp, Nat.cast_sub h]
      exact hdeg
    · rw [show P.card = 0 by omega, Nat.cast_zero]
      exact sum_nonneg fun e _ => (hx.1 e).1
  refine ⟨P,hp,⟨feasible,?_⟩,best⟩
  intro x hx
  have hnonneg : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  linarith [best x hx]

omit [Fintype E] [DecidableEq E] in
/-- Each free label occupies two of the available vertices. -/
theorem free_count (G : Network V F E) (hm : G.FreeMatching) :
    2 * Fintype.card F ≤ Fintype.card V := by
  have he := sum_singletons G.free G.free_loopless (fun _ => (1 : ℝ))
  have hs : (∑ v : V, ∑ _e ∈ edgeCut G.free {v}, (1 : ℝ)) ≤ ∑ _v : V, (1 : ℝ) := by
    refine sum_le_sum fun v _ => ?_
    have hsub : edgeCut G.free {v} ⊆ incidence G.free v := by
      intro e hed
      obtain ⟨a,ha,b,_,hab⟩ := mem_edgeCut.mp hed
      have := mem_singleton.mp ha
      subst a
      exact mem_incidence.mpr ⟨by rw [hab]; simp, G.free_loopless _⟩
    have hu := (card_le_card hsub).trans (hm v)
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hu
  rw [he] at hs
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at hs
  exact_mod_cast hs

/-- The one-block case of the paper, with the stronger factor-one bound. -/
theorem one_block (G : Network V F E) (hG : G.IsInstance)
    (hm : Fintype.card V - Fintype.card F = 1) :
    ∃ P : Finset E, P.card = 1 ∧ G.GoodOutput P ∧
      ∀ x : E → ℝ, G.LPFeasible x → (P.card : ℝ) ≤ ∑ e, x e := by
  have hv := hG.1
  have hcount := G.free_count hG.2.1
  obtain ⟨P,hP,hrest⟩ := G.two_vertices (by omega) hG.2.2
  exact ⟨P,by omega,hrest⟩

end MAP.Network
