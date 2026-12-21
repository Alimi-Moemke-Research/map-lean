/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Regions
public import MAP.RoundMove

/-!
# One deletion for nested tight shores

Choose a minimal uncrossed region with an internal candidate, then
a minimal tight shore with an internal candidate inside that region.
The full vertex set is admitted at both stages. When the second shore
is uncrossed, each endpoint needs at most one promotion. Otherwise
orient a crossing shore inside the first region.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {S T R : Finset V}

/-- The two minimality choices. In particular S is either the whole
vertex set or tight, and R is always uncrossed. -/
theorem choose_regions (hc : (candidates w).Nonempty) :
    ∃ R S : Finset V, S ⊆ R ∧ Uncrossed G w k R ∧ (S = univ ∨ Tight G w k S) ∧
      Internal G w S ∧
      (∀ T, T ⊂ S → Tight G w k T → ¬ Internal G w T) ∧
      (∀ T, T ⊂ R → Tight G w k T → Uncrossed G w k T → ¬ Internal G w T) := by
  obtain ⟨R,hR⟩ := exists_minimal_of_wellFoundedLT
    (fun R => Internal G w R ∧ Uncrossed G w k R ∧ (R = univ ∨ Tight G w k R))
    ⟨univ,internal_univ hc,uncrossed_univ G w k,.inl rfl⟩
  obtain ⟨S,hS⟩ := exists_minimal_of_wellFoundedLT
    (fun S => S ⊆ R ∧ Internal G w S ∧ (S = univ ∨ Tight G w k S))
    ⟨R,Subset.rfl,hR.1.1,hR.1.2.2⟩
  refine ⟨R,S,hS.1.1,hR.1.2.1,hS.1.2.2,hS.1.2.1,?_,?_⟩
  · intro T ht hti hi
    exact ht.2 (hS.le_of_le ⟨ht.1.trans hS.1.1,hi,.inr hti⟩ ht.1)
  · intro T ht hti hu hi
    exact ht.2 (hR.le_of_le ⟨hi,hu,.inr hti⟩ ht.1)

/-- Crossing a subset of R splits R. The orientation chosen inside R
still crosses the original subset. -/
theorem Uncrossed.orient_crossing (hR : Uncrossed G w k R) (hS : S ⊆ R)
    (ht : Tight G w k T) (hc : Crossing S T) :
    ∃ U : Finset V, U ⊆ R ∧ Tight G w k U ∧ Crossing S U := by
  obtain ⟨a,ha⟩ := hc.2.1
  obtain ⟨haS,haT⟩ := mem_inter.mp ha
  obtain ⟨b,hb⟩ := hc.1
  obtain ⟨hbS,hbT⟩ := mem_sdiff.mp hb
  rcases hR.orient ht ⟨a,mem_inter.mpr ⟨hS haS,haT⟩⟩ ⟨b,mem_sdiff.mpr ⟨hS hbS,hbT⟩⟩ with h|h
  · exact ⟨T,h.1,ht,hc⟩
  · exact ⟨Tᶜ,h.1,ht.compl,hc.compl_right⟩

/-- A candidate leaving a smaller set must leave any larger set with
no internal candidate. -/
theorem candidate_leaves_of_subset {e : E} (he : e ∈ candidates w)
    (hs : e ∈ edgeCut G S) (hst : S ⊆ T) (hnt : ¬ Internal G w T) :
    e ∈ edgeCut G T := by
  obtain ⟨a,ha,b,_,hab⟩ := mem_edgeCut.mp hs
  exact mem_edgeCut.mpr ⟨a,hst ha,b,mem_compl.mpr
    (fun hb => hnt ⟨e,he,a,hst ha,b,hb,hab⟩),hab⟩

variable [DecidableEq E]

/-- At one endpoint, choose another candidate leaving the smallest
tight shore separating the endpoints inside S, if such a shore exists.
It leaves every such shore by minimality of S. -/
theorem endpoint_promotions (hs : Safe G w k) (hk : k % 2 = 0)
    {e : E} (he : e ∈ candidates w) {a b : V} (hab : G e = s(a,b))
    (hmin : ∀ T, T ⊂ S → Tight G w k T → ¬ Internal G w T) :
    ∃ P : Finset E, P ⊆ candidates w ∧ e ∉ P ∧ P.card ≤ 1 ∧
      ∀ T, T ⊂ S → Tight G w k T → a ∈ T → b ∉ T → (edgeCut G T ∩ P).Nonempty := by
  let p : Finset V → Prop := fun T => T ⊂ S ∧ Tight G w k T ∧ a ∈ T ∧ b ∉ T
  by_cases hn : ∃ T, p T
  · obtain ⟨A,hA⟩ := exists_minimal_of_wellFoundedLT p hn
    obtain ⟨has,ha,haa,hba⟩ := hA.1
    have hce : e ∈ edgeCut G A := (mem_cut_of_eq hab).mpr (.inl ⟨haa,hba⟩)
    obtain ⟨f,hf,hfe⟩ := ha.other_candidate hk (mem_inter.mpr ⟨hce,he⟩)
    obtain ⟨hfA,hfc⟩ := mem_inter.mp hf
    refine ⟨{f},singleton_subset_iff.mpr hfc,fun h => hfe (mem_singleton.mp h).symm,
      by simp,?_⟩
    intro T ht hti hat hbt
    have hi := ha.inter hti hs ⟨a,mem_inter.mpr ⟨haa,hat⟩⟩ (by
      intro h
      have hb : b ∈ A ∪ T := h.symm ▸ mem_univ _
      exact (mem_union.mp hb).elim hba hbt)
    have hsub : A ⊆ A ∩ T := hA.le_of_le
      ⟨Finset.ssubset_of_subset_of_ssubset inter_subset_left has,hi,mem_inter.mpr ⟨haa,hat⟩,
        fun h => hba (mem_inter.mp h).1⟩ inter_subset_left
    exact ⟨f,mem_inter.mpr ⟨candidate_leaves_of_subset hfc hfA
      (hsub.trans inter_subset_right) (hmin T ht hti),mem_singleton_self f⟩⟩
  · refine ⟨∅,empty_subset _,notMem_empty _,by simp,?_⟩
    intro T ht hti hat hbt
    exact (hn ⟨T,ht,hti,hat,hbt⟩).elim

/-- If S is uncrossed, every tight shore separating the endpoints
has an orientation in S. Cover these shores with at most two promotions. -/
theorem nested_move (hs : Safe G w k) (hk : k % 2 = 0) (hu : Uncrossed G w k S)
    (hi : Internal G w S) (hmin : ∀ T, T ⊂ S → Tight G w k T → ¬ Internal G w T) :
    ∃ D P, Move G w k D P := by
  obtain ⟨e,he,a,ha,b,hb,hab⟩ := hi
  obtain ⟨P,hP,hneP,hcP,hcovP⟩ := endpoint_promotions hs hk he hab hmin
  obtain ⟨Q,hQ,hneQ,hcQ,hcovQ⟩ := endpoint_promotions hs hk he (hab.trans Sym2.eq_swap) hmin
  have inside (T : Finset V) (ht : Tight G w k T) (hT : T ⊂ S) (hce : e ∈ edgeCut G T) :
      (edgeCut G T ∩ (P ∪ Q)).Nonempty := by
    rcases (mem_cut_of_eq hab).mp hce with ⟨hat,hbt⟩|⟨hbt,hat⟩
    · exact (hcovP T hT ht hat hbt).mono (inter_subset_inter Subset.rfl subset_union_left)
    · exact (hcovQ T hT ht hbt hat).mono (inter_subset_inter Subset.rfl subset_union_right)
  refine ⟨{e},P ∪ Q,move_single G w k hs he (union_subset hP hQ)
    (fun h => (mem_union.mp h).elim hneP hneQ) ((card_union_le _ _).trans (by omega)) ?_⟩
  intro T ht hce
  have hsplit : (S ∩ T).Nonempty ∧ (S \ T).Nonempty := by
    rcases (mem_cut_of_eq hab).mp hce with ⟨hat,hbt⟩|⟨hbt,hat⟩
    · exact ⟨⟨a,mem_inter.mpr ⟨ha,hat⟩⟩,⟨b,mem_sdiff.mpr ⟨hb,hbt⟩⟩⟩
    · exact ⟨⟨b,mem_inter.mpr ⟨hb,hbt⟩⟩,⟨a,mem_sdiff.mpr ⟨ha,hat⟩⟩⟩
  rcases hu.orient ht hsplit.1 hsplit.2 with h|h
  · exact inside T ht h hce
  · simpa only [edgeCut_compl] using inside Tᶜ ht.compl h (by rwa [edgeCut_compl])

/-- Either a move is available, or there is a minimal tight shore
with an internal candidate crossed inside the minimal uncrossed region. -/
theorem nested_or_crossing (hs : Safe G w k) (hk : k % 2 = 0) (hc : (candidates w).Nonempty) :
    (∃ D P, Move G w k D P) ∨ ∃ R S U : Finset V, S ⊆ R ∧ U ⊆ R ∧
      Tight G w k S ∧ Tight G w k U ∧ Crossing S U ∧
      (∀ T, T ⊂ S → Tight G w k T → ¬ Internal G w T) ∧ Internal G w S ∧
      (∀ T, T ⊂ R → Tight G w k T → Uncrossed G w k T → ¬ Internal G w T) := by
  obtain ⟨R,S,hsub,hR,hS,hi,hmin,hminR⟩ := choose_regions (G := G) (k := k) hc
  by_cases hu : Uncrossed G w k S
  · exact .inl (nested_move hs hk hu hi hmin)
  right
  have ht : Tight G w k S := hS.resolve_left (by rintro rfl; exact hu (uncrossed_univ G w k))
  unfold Uncrossed at hu
  push Not at hu
  obtain ⟨T,hT,hc⟩ := hu
  obtain ⟨U,hU,hu,hc'⟩ := hR.orient_crossing hsub hT hc
  exact ⟨R,S,U,hsub,hU,ht,hu,hc',hmin,hi,hminR⟩

end MAP.EvenCuts
