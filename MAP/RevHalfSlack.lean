/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevHalfPairs

/-!
# Slack inside the middle sector

A cut that separates two pairs in the unfavorable direction has slack
at least two. The intersection with the first minimal shore separates
the first pair and the union separates the second. Both cuts have
positive slack, so submodularity gives the bound in one step.
-/

@[expose] public section
namespace MAP.EvenCuts.RevHalf

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {D T : Finset V} {e f p q : E}

theorem Partners.leaves (pair : Partners G w k D e p) (hi : ¬ Internal G w D) :
    e ∈ edgeCut G D :=
  leave_P hi pair.left ((pair.exits e pair.left).mpr (.inl rfl))

/-- The two exits cross exactly the same tight cuts with a shore inside D. -/
theorem Partners.cover (pair : Partners G w k D e p) (hs : Safe G w k)
    (hD : Tight G w k D) (hi : ¬ Internal G w D) (sub : T ⊆ D)
    (ht : Tight G w k T) (he : e ∈ edgeCut G T) : p ∈ edgeCut G T := by
  have hp := mem_cut_P hD (pair.symm.leaves hi)
  rw [← pair.shore] at hp
  exact cover_P_subset hs hD hi (pair.leaves hi) pair.right hp ht he sub

/-- Missing the promotion for one deletion costs at least one unit of slack. -/
theorem Partners.strict (pair : Partners G w k D e p) (hs : Safe G w k)
    (hD : Tight G w k D) (hi : ¬ Internal G w D) (sub : T ⊆ D)
    (he : e ∈ edgeCut G T) (hp : p ∉ edgeCut G T) : k < cap G w T := by
  obtain ⟨a,ha,b,hb,_⟩ := mem_edgeCut.mp he
  have ht : IsNonTrivialCut T :=
    ⟨⟨a,ha⟩,fun h => mem_compl.mp hb (h.symm ▸ mem_univ b)⟩
  exact lt_of_le_of_ne (hs _ ht) (fun h => hp (pair.cover hs hD hi sub ⟨ht,h.symm⟩ he))

/-- For an exit of D, only its endpoint in D matters on inner shores. -/
private theorem endpoint (he : e ∈ edgeCut G D) :
    ∃ a : V, ∀ U ⊆ D, e ∈ edgeCut G U ↔ a ∈ U := by
  obtain ⟨a,_,b,hb,hab⟩ := mem_edgeCut.mp he
  refine ⟨a,fun U hU => ?_⟩
  have hn : b ∉ U := fun h => mem_compl.mp hb (hU h)
  simp [mem_cut_of_eq hab,hn]

/-- If e and q leave T but neither partner does, the two missed
promotions are paid for by two distinct units of slack. -/
theorem two_slack (hs : Safe G w k) (hD : Tight G w k D) (hi : ¬ Internal G w D)
    (ep : Partners G w k D e p) (qf : Partners G w k D q f) (hef : e ≠ f) (hfp : f ≠ p)
    (sub : T ⊆ D) (he : e ∈ edgeCut G T) (hq : q ∈ edgeCut G T)
    (hp : p ∉ edgeCut G T) (hf : f ∉ edgeCut G T) : k + 2 ≤ cap G w T := by
  let R := P G w k D e
  have hr : R ⊆ D := P_subset _ _ _ _ _
  have hR : Tight G w k R := P_tight hD (ep.leaves hi)
  have heR : e ∈ edgeCut G R := mem_cut_P hD (ep.leaves hi)
  have hfR : f ∉ edgeCut G R := fun h =>
    ((ep.exits f qf.right).mp h).elim hef.symm hfp
  have hI : T ∩ R ⊆ D := inter_subset_left.trans sub
  have hU : T ∪ R ⊆ D := union_subset sub hr
  have h1 : k < cap G w (T ∩ R) := by
    obtain ⟨a,ha⟩ := endpoint (ep.leaves hi)
    apply ep.strict hs hD hi hI
    · exact (ha _ hI).mpr (mem_inter.mpr ⟨(ha T sub).mp he,(ha R hr).mp heR⟩)
    exact fun h => hp (cut_between inter_subset_left sub h (ep.symm.leaves hi))
  have h2 : k < cap G w (T ∪ R) := by
    obtain ⟨b,hb⟩ := endpoint (qf.symm.leaves hi)
    apply qf.strict hs hD hi hU (cut_between subset_union_left hU hq (qf.leaves hi))
    intro h
    exact (mem_union.mp ((hb _ hU).mp h)).elim
      (fun h => hf ((hb T sub).mpr h)) (fun h => hfR ((hb R hr).mpr h))
  have := cap_submod G w T R
  have := hR.2
  omega

end MAP.EvenCuts.RevHalf
