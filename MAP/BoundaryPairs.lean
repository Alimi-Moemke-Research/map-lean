/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.MinimalShore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Choosing candidates on two consecutive boundaries

For a tight middle sector D, its two incident boundaries account for all
positive capacity leaving D. If no pair on one boundary meets the same
minimal shore, parity supplies two pairs on opposite boundaries. Nesting of
minimal shores then forces the two incidences needed for the double deletion.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {A D C : Finset V} {e f : E}

/-- A label joining disjoint sectors crosses the second sector. -/
theorem boundary_cut (had : Disjoint A D) (he : e ∈ links G A D) :
    e ∈ edgeCut G D := by
  obtain ⟨a,ha,b,hb,hab⟩ := (mem_links G).mp he
  exact (mem_cut_of_eq hab).mpr (.inr ⟨hb,disjoint_left.mp had ha⟩)

omit [Fintype V] in
theorem disjoint_boundaries (G : E → Sym2 V) (had : Disjoint A D) (hac : Disjoint A C) :
    Disjoint (links G A D) (links G D C) := by
  refine disjoint_left.mpr fun e hel her => ?_
  obtain ⟨a,ha,b,_,hab⟩ := (mem_links G).mp hel
  rcases (mem_links_of_eq hab).mp her with h | h
  · exact disjoint_left.mp had ha h.1
  · exact disjoint_left.mp hac ha h.2

/-- Two half-capacity boundaries exhaust the positive exits from D. -/
theorem candidate_boundary (hk : 4 ∣ k) (ht : Tight G w k D)
    (had : Disjoint A D) (hdc : Disjoint D C) (hac : Disjoint A C)
    (hl : between G w A D = k / 2) (hr : between G w D C = k / 2)
    (hc : e ∈ candidates w) (he : e ∈ edgeCut G D) :
    e ∈ links G A D ∨ e ∈ links G D C := by
  classical
  by_contra hn
  have hne : e ∉ links G A D ∪ links G D C := fun h => hn (mem_union.mp h)
  have hsub : insert e (links G A D ∪ links G D C) ⊆ edgeCut G D := by
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact he
    rcases mem_union.mp hf with hf | hf
    · exact boundary_cut had hf
    · rw [links_comm] at hf
      exact boundary_cut hdc.symm hf
  have hsum : ∑ f ∈ insert e (links G A D ∪ links G D C), w f ≤ cap G w D :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert hne,sum_union (disjoint_boundaries G had hac),ht.2] at hsum
  change w e + (between G w A D + between G w D C) ≤ k at hsum
  rw [mem_candidates] at hc
  omega

/-- A deletion and a promotion on the same boundary. -/
def BoundaryPair (G : E → Sym2 V) (w : E → ℕ) (k : ℕ) (A D : Finset V) : Prop :=
  ∃ e f, e ∈ candidates w ∧ f ∈ candidates w ∧
    e ∈ links G A D ∧ f ∈ links G A D ∧ e ≠ f ∧ f ∈ edgeCut G (P G w k D e)

/-- Delete e and q. Promote f and p on their respective boundaries. -/
def BoundaryQuad (G : E → Sym2 V) (w : E → ℕ) (k : ℕ) (A D C : Finset V) : Prop :=
  ∃ e f p q, e ∈ candidates w ∧ f ∈ candidates w ∧ p ∈ candidates w ∧ q ∈ candidates w ∧
    e ∈ links G A D ∧ f ∈ links G A D ∧ p ∈ links G D C ∧ q ∈ links G D C ∧
    e ≠ f ∧ p ≠ q ∧ e ≠ p ∧ e ≠ q ∧ f ≠ p ∧ f ≠ q ∧
    p ∈ edgeCut G (P G w k D e) ∧ f ∈ edgeCut G (P G w k D q) ∧
    f ∉ edgeCut G (P G w k D e)

/-- If no promotion is available on the same boundary, use the other one. -/
private theorem opposite_P (hk : 4 ∣ k) (ht : Tight G w k D) (hi : ¬ Internal G w D)
    (had : Disjoint A D) (hdc : Disjoint D C) (hac : Disjoint A C)
    (hl : between G w A D = k / 2) (hr : between G w D C = k / 2)
    (hn : ¬ BoundaryPair G w k A D) (he : e ∈ candidates w) (hel : e ∈ links G A D) :
    ∃ p ∈ candidates w, p ∈ links G D C ∧ p ∈ edgeCut G (P G w k D e) := by
  obtain ⟨p,hp,hpe,hpP⟩ := other_P ht hk (boundary_cut had hel) he
  refine ⟨p,hp,?_,hpP⟩
  exact (candidate_boundary hk ht had hdc hac hl hr hp (leave_P hi hp hpP)).resolve_left
    fun hpl => hn ⟨e,p,he,hp,hel,hpl,hpe.symm,hpP⟩

/-- The middle sector supports either one deletion covered from its own boundary
or two deletions covered from opposite boundaries. -/
theorem boundary_choice (hs : Safe G w k) (hk : 4 ∣ k) (ht : Tight G w k D)
    (hi : ¬ Internal G w D) (had : Disjoint A D) (hdc : Disjoint D C) (hac : Disjoint A C)
    (hl : between G w A D = k / 2) (hr : between G w D C = k / 2)
    (he : e ∈ candidates w) (hel : e ∈ links G A D) :
    BoundaryPair G w k A D ∨ BoundaryPair G w k C D ∨ BoundaryQuad G w k A D C := by
  classical
  by_cases hn : BoundaryPair G w k A D
  · exact .inl hn
  by_cases hn' : BoundaryPair G w k C D
  · exact .inr (.inl hn')
  refine .inr (.inr ?_)
  -- The left boundary has even capacity, so it has a second candidate.
  have hpar : (links G A D ∩ candidates w).card % 2 = 0 := by
    rw [← between_parity,hl]
    omega
  obtain ⟨f,hf',hfe⟩ := other_of_even hpar (mem_inter.mpr ⟨hel,he⟩)
  obtain ⟨hfl,hf⟩ := mem_inter.mp hf'
  obtain ⟨p,hp,hpr,hpP⟩ := opposite_P hk ht hi had hdc hac hl hr hn he hel
  obtain ⟨q,hq,hqr,hqP⟩ := opposite_P hk ht hi had hdc hac hl hr hn hf hfl
  -- The shore of q lies inside that of f. Any left candidate leaving the former
  -- must therefore be f.
  have hqC : q ∈ links G C D := by rwa [links_comm]
  have hqf := P_mono hs ht hi (boundary_cut had hfl) hq hqP
  obtain ⟨r,hR,hRr,hRP⟩ := opposite_P hk ht hi hdc.symm had.symm hac.symm
    ((between_comm G w C D).trans hr) ((between_comm G w D A).trans hl) hn' hq hqC
  rw [links_comm] at hRr
  have hRf := cut_between hqf (P_subset _ _ _ _ _) hRP (boundary_cut had hRr)
  have heq : r = f := by
    by_contra hne
    exact hn ⟨f,r,hf,hR,hfl,hRr,Ne.symm hne,hRf⟩
  subst r
  -- If p = q, then f also leaves the shore of e.
  have hne : f ∉ edgeCut G (P G w k D e) := fun h =>
    hn ⟨e,f,he,hf,hel,hfl,hfe.symm,h⟩
  have hpq : p ≠ q := by
    rintro rfl
    exact hne (cut_between (P_mono hs ht hi (boundary_cut had hel) hp hpP)
      (P_subset _ _ _ _ _) hRP (boundary_cut had hfl))
  have hd := disjoint_left.mp (disjoint_boundaries G had hac)
  exact ⟨e,f,p,q,he,hf,hp,hq,hel,hfl,hpr,hqr,hfe.symm,hpq,
    fun h => hd hel (h.symm ▸ hpr),fun h => hd hel (h.symm ▸ hqr),
    fun h => hd hfl (h.symm ▸ hpr),fun h => hd hfl (h.symm ▸ hqr),hpP,hRP,hne⟩

end MAP.EvenCuts
