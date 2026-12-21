/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SingleSector

/-!
# Pairing the candidates leaving the middle sector

In the absence of a same-boundary move, each candidate has a unique
partner on the opposite boundary. Their smallest tight shores agree
and exactly these two candidates leave that shore.
-/

@[expose] public section
namespace MAP.EvenCuts.RevHalf

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {A D C : Finset V} {e p q : E}

/-- The two candidates have the same smallest tight shore in D and
are the only candidates leaving it. -/
structure Partners (G : E → Sym2 V) (w : E → ℕ) (k : ℕ) (D : Finset V) (e p : E) : Prop where
  left : e ∈ candidates w
  right : p ∈ candidates w
  ne : e ≠ p
  shore : P G w k D e = P G w k D p
  exits : ∀ r ∈ candidates w, r ∈ edgeCut G (P G w k D e) ↔ r = e ∨ r = p

theorem Partners.symm (h : Partners G w k D e p) : Partners G w k D p e := by
  refine ⟨h.right,h.left,h.ne.symm,h.shore.symm,fun r hr => ?_⟩
  rw [← h.shore,h.exits r hr,or_comm]

theorem Partners.unique (hp : Partners G w k D e p) (hq : Partners G w k D e q) :
    p = q :=
  ((hq.exits p hp.right).mp ((hp.exits p hp.right).mpr (.inr rfl))).resolve_left hp.ne.symm

/-- Without a same-boundary pair, a second candidate at this shore
must lie on the opposite boundary. -/
private theorem opposite (hk : 4 ∣ k) (hD : Tight G w k D) (hi : ¬ Internal G w D)
    (had : Disjoint A D) (hdc : Disjoint D C) (hac : Disjoint A C)
    (hl : between G w A D = k / 2) (hr : between G w D C = k / 2)
    (hn : ¬ BoundaryPair G w k A D) (he : e ∈ candidates w) (el : e ∈ links G A D) :
    ∃ p ∈ candidates w, p ∈ links G D C ∧ p ≠ e ∧ p ∈ edgeCut G (P G w k D e) := by
  obtain ⟨p,hp,hpe,hpP⟩ := other_P hD hk (boundary_cut had el) he
  refine ⟨p,hp,?_,hpe,hpP⟩
  exact (candidate_boundary hk hD had hdc hac hl hr hp (leave_P hi hp hpP)).resolve_left
    fun pl => hn ⟨e,p,he,hp,el,pl,hpe.symm,hpP⟩

/-- Parity first gives p leaving the shore of e. Applying parity to the
smaller shore of p forces e to leave it, giving equality and uniqueness.
Exchanging A and C gives the pairing in the reverse direction. -/
theorem unique_partner (hs : Safe G w k) (hk : 4 ∣ k) (hD : Tight G w k D)
    (hi : ¬ Internal G w D) (had : Disjoint A D) (hdc : Disjoint D C) (hac : Disjoint A C)
    (hl : between G w A D = k / 2) (hr : between G w D C = k / 2)
    (hn : ¬ BoundaryPair G w k A D) (hm : ¬ BoundaryPair G w k C D)
    (he : e ∈ candidates w) (el : e ∈ links G A D) :
    ∃! p, p ∈ links G D C ∧ Partners G w k D e p := by
  obtain ⟨p,hp,pl,hpe,hpP⟩ := opposite hk hD hi had hdc hac hl hr hn he el
  have pC : p ∈ links G C D := by rwa [links_comm]
  have sub := P_mono hs hD hi (boundary_cut had el) hp hpP
  have only_left (r : E) (hc : r ∈ candidates w) (rl : r ∈ links G A D)
      (hcut : r ∈ edgeCut G (P G w k D e)) : r = e := by
    by_contra hne
    exact hn ⟨e,r,he,hc,el,rl,Ne.symm hne,hcut⟩
  obtain ⟨r,hc,rl,_,hrP⟩ := opposite hk hD hi hdc.symm had.symm hac.symm
    ((between_comm G w C D).trans hr) ((between_comm G w D A).trans hl) hm hp pC
  rw [links_comm] at rl
  have hre := only_left r hc rl (cut_between sub (P_subset _ _ _ _ _) hrP (boundary_cut had rl))
  subst r
  have eq := Subset.antisymm (P_mono hs hD hi (boundary_cut hdc.symm pC) he hrP) sub
  have pair : Partners G w k D e p := by
    refine ⟨he,hp,hpe.symm,eq,fun r hc => ⟨fun hcut => ?_,?_⟩⟩
    · rcases candidate_boundary hk hD had hdc hac hl hr hc (leave_P hi hc hcut) with l | l
      · exact .inl (only_left r hc l hcut)
      right
      by_contra hne
      rw [links_comm] at l
      rw [eq] at hcut
      exact hm ⟨p,r,hp,hc,pC,l,Ne.symm hne,hcut⟩
    rintro (rfl | rfl)
    · exact mem_cut_P hD (boundary_cut had el)
    · exact hpP
  exact ⟨p,⟨pl,pair⟩,fun _ h => h.2.unique pair⟩

end MAP.EvenCuts.RevHalf
