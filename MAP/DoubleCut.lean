/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RoundMove
public import MAP.MinimalShore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Safety of the two-deletion move in the central sector

A tight cut inside X is compensated separately for each deletion. For
a cut with one unit of slack, intersect with the smallest tight shore
at the first deleted edge. If its promotion is missed, submodularity
makes the union tight, forcing the other promotion. For cuts crossing
X, the internal capacities on the two sides already suffice.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : E → Sym2 V} {w : E → ℕ} {k : ℕ} {X Y T : Finset V} {e f p q : E}

/-- For an edge leaving X, its endpoint in X determines whether it
leaves any smaller shore. -/
private theorem exit_inside (he : e ∈ edgeCut G X) :
    ∃ a ∈ X, ∀ U ⊆ X, e ∈ edgeCut G U ↔ a ∈ U := by
  obtain ⟨a,ha,b,hb,hab⟩ := mem_edgeCut.mp he
  refine ⟨a,ha,fun U hU => ?_⟩
  have hn : b ∉ U := fun h => mem_compl.mp hb (hU h)
  simp [mem_cut_of_eq hab,hn]

private theorem compensate (hs : Safe G w k) (hX : Tight G w k X)
    (he : e ∈ edgeCut G X) (hp : p ∈ edgeCut G X)
    (hpPe : p ∈ edgeCut G (P G w k X e)) (hT : Tight G w k T) (ht : T ⊆ X)
    (heT : e ∈ edgeCut G T) : p ∈ edgeCut G T :=
  cut_between (P_min hs hX he hT ht heT) ht hpPe hp

/-- A shore inside X with one unit of slack cannot lose two units.
The exclusion of f from the cut of P_e uses the uniqueness of e on
its own boundary at that shore. -/
theorem one_slack (hs : Safe G w k) (hX : Tight G w k X)
    (he : e ∈ edgeCut G X) (hq : q ∈ edgeCut G X)
    (hpX : p ∈ edgeCut G X) (hfX : f ∈ edgeCut G X)
    (hpPe : p ∈ edgeCut G (P G w k X e)) (hfPq : f ∈ edgeCut G (P G w k X q))
    (hfn : f ∉ edgeCut G (P G w k X e))
    (ht : T ⊆ X) (hcap : cap G w T ≤ k + 1)
    (heT : e ∈ edgeCut G T) (hqT : q ∈ edgeCut G T) :
    p ∈ edgeCut G T ∨ f ∈ edgeCut G T := by
  by_cases hp : p ∈ edgeCut G T
  · exact .inl hp
  right
  let R := P G w k X e
  have hr : R ⊆ X := P_subset _ _ _ _ _
  have hR : Tight G w k R := P_tight hX he
  obtain ⟨a,_,ha⟩ := exit_inside he
  have haT := (ha T ht).mp heT
  have haR := (ha R hr).mp (mem_cut_P hX he)
  have hi : T ∩ R ⊆ X := inter_subset_left.trans ht
  have hu : T ∪ R ⊆ X := union_subset ht hr
  have proper (U : Finset V) (hu' : U ⊆ X) (hau : a ∈ U) : IsNonTrivialCut U :=
    ⟨⟨a,hau⟩,fun h => hX.1.2 (eq_univ_of_forall (fun v => hu' (h.symm ▸ mem_univ v)))⟩
  have hai : a ∈ T ∩ R := mem_inter.mpr ⟨haT,haR⟩
  have hni := proper _ hi hai
  have hnu := proper _ hu (mem_union_left _ haT)
  have hlarge : k < cap G w (T ∩ R) := by
    refine lt_of_le_of_ne (hs _ hni) (fun h => hp ?_)
    have hpi := compensate hs hX he hpX hpPe ⟨hni,h.symm⟩ hi ((ha _ hi).mpr hai)
    exact cut_between inter_subset_left ht hpi hpX
  have htight : Tight G w k (T ∪ R) := by
    refine ⟨hnu,?_⟩
    have := cap_submod G w T R
    have := hR.2
    have := hs _ hnu
    omega
  have hf := compensate hs hX hq hfX hfPq htight hu
    (cut_between subset_union_left hu hqT hq)
  obtain ⟨v,_,hv⟩ := exit_inside hfX
  exact (hv _ ht).mpr ((mem_union.mp ((hv _ hu).mp hf)).resolve_right
    (fun h => hfn ((hv _ hr).mpr h)))

variable [DecidableEq E]

omit [Fintype E] in
private theorem card_pair_inter (C : Finset E) (hne : e ≠ q) :
    (C ∩ {e,q}).card = (if e ∈ C then 1 else 0) + (if q ∈ C then 1 else 0) := by
  have hdis : Disjoint ({e} : Finset E) {q} := by simp [hne]
  rw [← singleton_union,inter_union_distrib_left,
    card_union_of_disjoint (hdis.mono inter_subset_right inter_subset_right)]
  by_cases he : e ∈ C <;> by_cases hq : q ∈ C <;> simp [he,hq]

/-- Every deletion on a tight inner shore has its own promotion. Only
the one-slack case requires an additional argument. -/
theorem double_inside (hs : Safe G w k) (hX : Tight G w k X)
    (he : e ∈ edgeCut G X) (hq : q ∈ edgeCut G X) (hfp : f ≠ p)
    (hpX : p ∈ edgeCut G X) (hfX : f ∈ edgeCut G X)
    (hpPe : p ∈ edgeCut G (P G w k X e)) (hfPq : f ∈ edgeCut G (P G w k X q))
    (hfn : f ∉ edgeCut G (P G w k X e)) (hT : IsNonTrivialCut T) (ht : T ⊆ X) :
    k + (edgeCut G T ∩ {e,q}).card ≤ cap G w T + (edgeCut G T ∩ {f,p}).card := by
  have heq : e ≠ q := fun h => hfn (h.symm ▸ hfPq)
  rw [card_pair_inter _ heq,card_pair_inter _ hfp]
  have hmin := hs T hT
  have he' (h : cap G w T = k) := compensate hs hX he hpX hpPe ⟨hT,h⟩ ht
  have hq' (h : cap G w T = k) := compensate hs hX hq hfX hfPq ⟨hT,h⟩ ht
  have hb := one_slack hs hX he hq hpX hfX hpPe hfPq hfn ht
  split_ifs <;> grind

private theorem internal_subset (G : E → Sym2 V) (X T : Finset V) :
    links G (X ∩ T) (X \ T) ⊆ edgeCut G T ∩ links G X X := by
  intro i hi
  obtain ⟨a,ha,b,hb,hab⟩ := (mem_links G).mp hi
  obtain ⟨haX,haT⟩ := mem_inter.mp ha
  obtain ⟨hbX,hbT⟩ := mem_sdiff.mp hb
  exact mem_inter.mpr ⟨mem_edgeCut.mpr ⟨a,haT,b,mem_compl.mpr hbT,hab⟩,
    (mem_links G).mpr ⟨a,haX,b,hbX,hab⟩⟩

omit [Fintype V] [DecidableEq E] in
private theorem disjoint_internal (G : E → Sym2 V) (hxy : Disjoint X Y) :
    Disjoint (links G X X) (links G Y Y) := by
  refine disjoint_left.mpr ?_
  intro i hi hj
  obtain ⟨a,ha,b,_,hab⟩ := (mem_links G).mp hi
  rcases (mem_links_of_eq hab).mp hj with h | h
  · exact disjoint_left.mp hxy ha h.1
  · exact disjoint_left.mp hxy ha h.2

/-- A cut splitting two disjoint tight sectors retains at least k units
of capacity if neither sector loses an internal edge. -/
theorem two_split_after_change {D : Finset E}
    (hs : Safe G w k) (hX : Tight G w k X) (hY : Tight G w k Y)
    (hxy : Disjoint X Y) (htx : Splits T X) (hty : Splits T Y)
    (hdx : Disjoint D (links G X X)) (hdy : Disjoint D (links G Y Y)) (U : Finset E) :
    k ≤ cap G (change w D U) T := by
  let L := links G (X ∩ T) (X \ T)
  let R := links G (Y ∩ T) (Y \ T)
  have hl := internal_subset G X T
  have hr := internal_subset G Y T
  have hl' : L ⊆ links G X X := hl.trans inter_subset_right
  have hr' : R ⊆ links G Y Y := hr.trans inter_subset_right
  have hdis : Disjoint L R := (disjoint_internal G hxy).mono hl' hr'
  have hd : Disjoint D (L ∪ R) :=
    disjoint_union_right.mpr ⟨hdx.mono_right hl',hdy.mono_right hr'⟩
  have hsub : L ∪ R ⊆ edgeCut G T :=
    union_subset (hl.trans inter_subset_left) (hr.trans inter_subset_left)
  have hcost : between G w (X ∩ T) (X \ T) + between G w (Y ∩ T) (Y \ T) ≤
      cap G (change w D U) T := by
    calc
      _ = ∑ i ∈ L ∪ R, w i := (sum_union hdis).symm
      _ ≤ ∑ i ∈ L ∪ R, change w D U i := by
        refine sum_le_sum fun i hi => ?_
        rw [change,ite_eq_right (disjoint_right.mp hd hi)]
        split <;> omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hx := hX.split_bound hs htx.1 htx.2
  have hy := hY.split_bound hs hty.1 hty.2
  omega

omit [DecidableEq E] in
private theorem exits_not_internal {D : Finset E} (hd : D ⊆ edgeCut G X) :
    Disjoint D (links G X X) := by
  refine disjoint_left.mpr ?_
  intro i hi h
  obtain ⟨a,ha,b,hb,hab⟩ := (mem_links G).mp h
  rcases (mem_cut_of_eq hab).mp (hd hi) with h | h
  · exact h.2 hb
  · exact h.2 ha

/-- Crossing a tight sector splits both it and its complement. Any
deletions confined to the boundary preserve these internal capacities. -/
theorem crossing_after_change {D : Finset E}
    (hs : Safe G w k) (hX : Tight G w k X) (hc : Crossing X T)
    (hd : D ⊆ edgeCut G X) (U : Finset E) :
    k ≤ cap G (change w D U) T := by
  have hd' : D ⊆ edgeCut G Xᶜ := by rwa [edgeCut_compl]
  exact two_split_after_change hs hX hX.compl disjoint_compl_right
    ⟨hc.2.1,hc.1⟩ ⟨hc.compl_left.2.1,hc.compl_left.1⟩
    (exits_not_internal hd) (exits_not_internal hd') U

end MAP.EvenCuts
