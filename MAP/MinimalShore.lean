/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Regions
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Minimal tight shores at a sector boundary

Fix a label leaving a tight sector. Intersecting two tight subsets
crossed by that label preserves tightness and keeps its endpoint inside.
The smallest such subset determines which promotions cover every tight
cut through the original label that splits the sector.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {X T : Finset V} {e f : E}

/-- A cut with shore T separates two vertices of X. -/
def Splits (T X : Finset V) : Prop := (X ∩ T).Nonempty ∧ (X \ T).Nonempty

/-- An edge cut by two nested shores crosses all intermediate shores. -/
theorem cut_between {A B C : Finset V} (ha : A ⊆ B) (hb : B ⊆ C)
    (h1 : e ∈ edgeCut G A) (h2 : e ∈ edgeCut G C) : e ∈ edgeCut G B := by
  obtain ⟨a,ha',b,_,he⟩ := mem_edgeCut.mp h1
  have hn := ((mem_cut_of_eq he).mp h2).resolve_right (fun h => h.2 (hb (ha ha')))
  exact (mem_cut_of_eq he).mpr (.inl ⟨ha ha',fun h => hn.2 (hb h)⟩)

/-- Minimize cardinality among the tight subsets crossed by e. -/
theorem tight_shore_exists (hX : Tight G w k X) (he : e ∈ edgeCut G X) :
    ∃ U ⊆ X, Tight G w k U ∧ e ∈ edgeCut G U ∧
      ∀ T ⊆ X, Tight G w k T → e ∈ edgeCut G T → U.card ≤ T.card := by
  classical
  let L := X.powerset.filter fun T => Tight G w k T ∧ e ∈ edgeCut G T
  have hx : X ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hX,he⟩
  obtain ⟨U,hu,hmin⟩ := exists_min_image L card ⟨X,hx⟩
  obtain ⟨hs,ht,hc⟩ := mem_filter.mp hu
  exact ⟨U,mem_powerset.mp hs,ht,hc,fun T htx hT het =>
    hmin T (mem_filter.mpr ⟨mem_powerset.mpr htx,hT,het⟩)⟩

/-- The selected shore is empty on inputs without a tight sector and exit. -/
noncomputable def P (G : E → Sym2 V) (w : E → ℕ) (k : ℕ) (X : Finset V) (e : E) :
    Finset V := by
  classical
  exact if h : Tight G w k X ∧ e ∈ edgeCut G X then (tight_shore_exists h.1 h.2).choose else ∅

theorem P_subset (G : E → Sym2 V) (w : E → ℕ) (k : ℕ) (X : Finset V) (e : E) :
    P G w k X e ⊆ X := by
  unfold P
  split
  next h => exact (tight_shore_exists h.1 h.2).choose_spec.1
  exact empty_subset _

private theorem P_spec (hX : Tight G w k X) (he : e ∈ edgeCut G X) :
    Tight G w k (P G w k X e) ∧ e ∈ edgeCut G (P G w k X e) ∧
      ∀ T ⊆ X, Tight G w k T → e ∈ edgeCut G T → (P G w k X e).card ≤ T.card := by
  rw [P,dite_eq_left (And.intro hX he)]
  exact (tight_shore_exists hX he).choose_spec.2

theorem P_tight (hX : Tight G w k X) (he : e ∈ edgeCut G X) :
    Tight G w k (P G w k X e) := (P_spec hX he).1

theorem mem_cut_P (hX : Tight G w k X) (he : e ∈ edgeCut G X) :
    e ∈ edgeCut G (P G w k X e) := (P_spec hX he).2.1

/-- A candidate leaving the selected shore cannot stop inside the sector. -/
theorem leave_P (hi : ¬ Internal G w X) (hf : f ∈ candidates w)
    (hfp : f ∈ edgeCut G (P G w k X e)) : f ∈ edgeCut G X := by
  obtain ⟨a,ha,b,_,hab⟩ := mem_edgeCut.mp hfp
  have haX := P_subset _ _ _ _ _ ha
  exact (mem_cut_of_eq hab).mpr (.inl ⟨haX,fun hb => hi ⟨f,hf,a,haX,b,hb,hab⟩⟩)

/-- Parity supplies a second candidate at this shore. -/
theorem other_P (hX : Tight G w k X) (hk : 4 ∣ k)
    (he : e ∈ edgeCut G X) (hc : e ∈ candidates w) :
    ∃ f ∈ candidates w, f ≠ e ∧ f ∈ edgeCut G (P G w k X e) := by
  classical
  obtain ⟨f,hf,hne⟩ := (P_tight hX he).other_candidate (by omega)
    (mem_inter.mpr ⟨mem_cut_P hX he,hc⟩)
  exact ⟨f,(mem_inter.mp hf).2,hne,(mem_inter.mp hf).1⟩

/-- The selected shore lies in every tight subset cut by the same label. -/
theorem P_min (hs : Safe G w k) (hX : Tight G w k X) (he : e ∈ edgeCut G X)
    (hT : Tight G w k T) (ht : T ⊆ X) (het : e ∈ edgeCut G T) :
    P G w k X e ⊆ T := by
  let U := P G w k X e
  have hu : U ⊆ X := P_subset _ _ _ _ _
  obtain ⟨a,_,b,hb,hab⟩ := mem_edgeCut.mp he
  have hn := mem_compl.mp hb
  have haU : a ∈ U := (((mem_cut_of_eq hab).mp (mem_cut_P hX he)).resolve_right
    (fun h => hn (hu h.1))).1
  have haT : a ∈ T := (((mem_cut_of_eq hab).mp het).resolve_right (fun h => hn (ht h.1))).1
  have ha : a ∈ U ∩ T := mem_inter.mpr ⟨haU,haT⟩
  have hproper : U ∪ T ≠ univ := fun h =>
    hn (union_subset hu ht (show b ∈ U ∪ T by rw [h]; exact mem_univ _))
  have hi := (uncross hs (P_tight hX he) hT ⟨a,ha⟩ hproper).1
  have hcut : e ∈ edgeCut G (U ∩ T) :=
    (mem_cut_of_eq hab).mpr (.inl ⟨ha,fun h => hn (hu (mem_inter.mp h).1)⟩)
  have hc : U.card ≤ (U ∩ T).card :=
    (P_spec hX he).2.2 _ (inter_subset_left.trans hu) hi hcut
  have heq : U ∩ T = U := eq_of_subset_of_card_le inter_subset_left hc
  exact (show U ⊆ U ∩ T from heq.symm.le).trans inter_subset_right

/-- A second exit of the selected shore has its own selected shore inside. -/
theorem P_mono (hs : Safe G w k) (hX : Tight G w k X) (hi : ¬ Internal G w X)
    (he : e ∈ edgeCut G X) (hf : f ∈ candidates w)
    (hfp : f ∈ edgeCut G (P G w k X e)) :
    P G w k X f ⊆ P G w k X e :=
  P_min hs hX (leave_P hi hf hfp) (P_tight hX he) (P_subset _ _ _ _ _) hfp

/-- Orient a noncrossing cut that splits a sector toward its inner side. -/
theorem Splits.orient (hsp : Splits T X) (hn : ¬ Crossing X T) :
    T ⊆ X ∨ Tᶜ ⊆ X := by
  by_cases h : T ⊆ X
  · exact .inl h
  obtain ⟨x,hx,hxX⟩ := not_subset.mp h
  right
  intro y hy
  by_contra hyX
  exact hn ⟨hsp.2,hsp.1,⟨x,mem_sdiff.mpr ⟨hx,hxX⟩⟩,
    y,mem_compl.mpr (fun h => (mem_union.mp h).elim hyX (mem_compl.mp hy))⟩

/-- At every tight shore inside X crossed by e, promoting f compensates
for deleting e. -/
theorem cover_P_subset (hs : Safe G w k) (hX : Tight G w k X) (hi : ¬ Internal G w X)
    (he : e ∈ edgeCut G X) (hf : f ∈ candidates w) (hfp : f ∈ edgeCut G (P G w k X e))
    (hT : Tight G w k T) (het : e ∈ edgeCut G T) (ht : T ⊆ X) :
    f ∈ edgeCut G T :=
  cut_between (P_min hs hX he hT ht het) ht hfp (leave_P hi hf hfp)

/-- A tight cut through a candidate cannot cross the sector because
the two diagonal capacities of crossing tight cuts vanish. Thus it
suffices to consider the shore inside the sector. -/
theorem cover_P (hs : Safe G w k) (hX : Tight G w k X) (hi : ¬ Internal G w X)
    (he : e ∈ edgeCut G X) (hc : e ∈ candidates w)
    (hf : f ∈ candidates w) (hfp : f ∈ edgeCut G (P G w k X e))
    (hT : Tight G w k T) (het : e ∈ edgeCut G T) (hsp : Splits T X) :
    f ∈ edgeCut G T := by
  have hn : ¬ Crossing X T := fun h => h.not_both hs hX hT hc he het
  rcases hsp.orient hn with ht | ht
  · exact cover_P_subset hs hX hi he hf hfp hT het ht
  · have het' : e ∈ edgeCut G Tᶜ := by rwa [edgeCut_compl]
    rw [← edgeCut_compl]
    exact cover_P_subset hs hX hi he hf hfp hT.compl het' ht

/-- One promotion handles all tight cuts through e splitting this sector. -/
theorem sector_promotion (hs : Safe G w k) (hk : 4 ∣ k)
    (hX : Tight G w k X) (hi : ¬ Internal G w X)
    (he : e ∈ edgeCut G X) (hc : e ∈ candidates w) :
    ∃ f ∈ candidates w, f ≠ e ∧ f ∈ edgeCut G X ∧
      ∀ T, Tight G w k T → e ∈ edgeCut G T → Splits T X → f ∈ edgeCut G T := by
  obtain ⟨f,hf,hne,hfp⟩ := other_P hX hk he hc
  exact ⟨f,hf,hne,leave_P hi hf hfp,fun _ => cover_P hs hX hi he hc hf hfp⟩

end MAP.EvenCuts
