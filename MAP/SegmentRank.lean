/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SegmentWhole
public import MAP.SegmentMass
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rank after removing a small mass of terminal links

On the retained columns each pair of consecutive shores either has
identical rows or has sum equal to the difference shore's row. It
therefore suffices to keep the first row in each chain, together with
the lifted projections. Restricting a full-rank matrix to a subset
of its columns preserves full column rank.
-/

@[expose] public section
noncomputable section
namespace MAP.Segment

open Finset MAP.Forest MAP.TightRows MAP.BasicPoint Cslib.Multigraph Submodule

variable {V F E : Type} [Fintype V] [DecidableEq V] [Fintype F] [Fintype E]
    [DecidableEq E] {G : Network V F E} {K S T : Finset V} {O L : Finset (Finset V)}
    {p : Finset V → V} {x : E → ℝ} {D A : Finset E}

def restricted (G : Network V F E) (A : Finset E) (S : Finset V) : ↥A → ℝ :=
  fun e => row G S e.val

def generators (G : Network V F E) (p : Finset V → V) (O : Finset (Finset V)) (r : V) :=
  first G p O ∪ lifted G p O r

def space (G : Network V F E) (A : Finset E) (B : Finset (Finset V)) :=
  span ℝ (restricted G A '' (↑B : Set (Finset V)))

omit [Fintype F] in
theorem in_space {B : Finset (Finset V)} (hs : S ∈ B) :
    restricted G A S ∈ space G A B := subset_span (Set.mem_image_of_mem _ hs)

variable {r : V}

theorem Whole.contained (h : Whole G p S) (hs : S ∈ enlarged G p O)
    (ha : A ⊆ terminalLinks G) (r : V) :
    restricted G A S ∈ space G A (generators G p O r) := by
  obtain ⟨T,ht,he⟩ := h.lift hs r
  have heq : restricted G A S = restricted G A T := by
    funext e
    exact (he e.val (ha e.property)).symm
  rw [heq]
  exact in_space (mem_union_right _ ht)

theorem slice_contained (ho : Shores G x O) (hp : Anchors G p)
    (hk : K ∈ parts G) (ha : A ⊆ terminalLinks G \ discarded G p O)
    (r : V) (ht : T ∈ slice G p O K) :
    restricted G A T ∈ space G A (generators G p O r) := by
  let W := space G A (generators G p O r)
  have hs : A ⊆ terminalLinks G := ha.trans sdiff_subset
  suffices hh : ∀ n : ℕ, ∀ U ∈ slice G p O K, U.card = n → restricted G A U ∈ W from
    hh _ T ht rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hu hn
    rcases head_or_gap hk hu with hh|⟨B,hb⟩
    · exact in_space (mem_union_left _ (mem_biUnion.mpr ⟨K,hk,hh⟩))
    have hi := ih B.card (hn ▸ card_lt_card (Laminar.child_ssubset hb.child)) B hb.left rfl
    rcases hb.row_cases with he|he
    · have hrow : restricted G A U = restricted G A B := by
        funext e
        exact (he e.val (hs e.property)).symm
      rwa [hrow]
    · have hrow : restricted G A B + restricted G A U = restricted G A (U \ B) := by
        funext e
        exact he e.val (hs e.property) (mem_sdiff.mp (ha e.property)).2
      have hm : U \ B ∈ enlarged G p O :=
        mem_enlarged.mpr (Or.inr ⟨K,B,U,hb,rfl⟩)
      have hd : restricted G A B + restricted G A U ∈ W :=
        hrow.symm ▸ (hb.whole ho hp).contained hm hs r
      simpa only [add_sub_cancel_left] using W.sub_mem hd hi

theorem shore_contained (ho : Shores G x O) (hp : Anchors G p)
    (ha : A ⊆ terminalLinks G \ discarded G p O)
    (r : V) (hs : S ∈ O) : restricted G A S ∈ space G A (generators G p O r) := by
  by_cases hw : Whole G p S
  · exact hw.contained (mem_union_left _ hs) (ha.trans sdiff_subset) r
  unfold Whole at hw
  push Not at hw
  obtain ⟨K,hk,v,hv,hn⟩ := hw
  by_cases hu : p K ∈ S
  · have hn' : v ∉ S := fun h => hn.elim (fun h => h.2 hu) (fun hh => hh.1 h)
    have hc : Sᶜ ∈ slice G p O K := mem_slice.mpr
      ⟨ho.closed _ hs,fun h => mem_compl.mp h hu,⟨v,mem_inter.mpr ⟨hv,mem_compl.mpr hn'⟩⟩⟩
    have hh := slice_contained ho hp hk ha r hc
    have he : restricted G A Sᶜ = restricted G A S := by
      funext e
      rw [restricted,restricted,row_compl]
    rwa [he] at hh
  · have hn' : v ∈ S := by
      by_contra hv'
      exact hn.elim (fun h => hv' h.1) (fun h => hu h.2)
    exact slice_contained ho hp hk ha r (mem_slice.mpr ⟨hs,hu,⟨v,mem_inter.mpr ⟨hv,hn'⟩⟩⟩)

omit [Fintype F] in
theorem rank_transfer {B : Finset (Finset V)} (ha : A ⊆ D)
    (hi : LinearIndependent ℝ (fun i : ↥L => restricted G D i.val))
    (hc : L.card = D.card) (hs : ∀ S ∈ L, restricted G A S ∈ space G A B) :
    A.card ≤ B.card := by
  classical
  let f : ↥A → ↥D := fun e => ⟨e.val,ha e.property⟩
  let φ := LinearMap.funLeft ℝ ℝ f
  have hf : Function.Injective f :=
    fun a b he => Subtype.ext (congrArg (Subtype.val : ↥D → E) he)
  have hφ : Function.Surjective φ := LinearMap.funLeft_surjective_of_injective ℝ ℝ f hf
  let R := fun i : ↥L => restricted G D i.val
  have htop : span ℝ (Set.range R) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have he : Fintype.card ↥L = Module.finrank ℝ (span ℝ (Set.range R)) :=
      linearIndependent_iff_card_eq_finrank_span.mp hi
    rw [← he,Module.finrank_pi,
      Fintype.card_coe,Fintype.card_coe,hc]
  have hle : (⊤ : Submodule ℝ (↥A → ℝ)) ≤ space G A B := by
    rw [← LinearMap.range_eq_top.mpr hφ,← Submodule.map_top,← htop,Submodule.map_span]
    apply span_le.mpr
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact hs i.val i.property
  have hb : (span ℝ (↑(B.image (restricted G A)) : Set (↥A → ℝ))) = ⊤ := by
    rw [coe_image]
    exact top_unique hle
  have hh := finrank_span_finset_le_card (R := ℝ) (B.image (restricted G A))
  change Module.finrank ℝ (span ℝ (↑(B.image (restricted G A)) : Set (↥A → ℝ))) ≤ _ at hh
  rw [hb,finrank_top,Module.finrank_pi,Fintype.card_coe] at hh
  exact hh.trans card_image_le

theorem rank_bound (hf : IsForest G) (hp : Anchors G p) (hx : G.LPFeasible x)
    (hl : Laminar.IsLaminar L) (hL : L ⊆ oriented G x 2 r)
    (hi : LinearIndependent ℝ (fun i : ↥L => restricted G (fractional x) i.val))
    (hc : L.card = (fractional x).card) (hA : A ⊆ fractional x)
    (ha : A ⊆ terminalLinks G \ discarded G p (both G L)) :
    A.card ≤ 3 * (parts G).card + 2 * branching G := by
  have ho := both_shores hL hl
  have hgen : (generators G p (both G L) r).card ≤ 3 * (parts G).card + 2 * branching G := by
    have h := (card_union_le _ _).trans
      (Nat.add_le_add (first_count hf ho hp) (lifted_count ho hp r))
    unfold generators
    omega
  apply le_trans _ hgen
  apply rank_transfer hA hi hc
  intro S hs
  by_cases h : (edgeCut G.free S).card ≤ 1
  · exact shore_contained ho hp ha r (mem_both.mpr ⟨Or.inl hs,h⟩)
  have hfix : 2 ≤ (BridgeRank.fixed G ∅ S).card := by
    rw [BridgeRank.fixed,card_disjSum]
    omega
  have hpos : ∀ e ∈ A, 0 < BridgeRank.residual ∅ x e := by
    intro e he
    simpa only [BridgeRank.residual,notMem_empty,ite_false] using (mem_fractional.mp (hA he)).1
  have hz : restricted G A S = 0 := BridgeRank.row_zero
    (fun e => (hx.1 e).1) (fun e he => (notMem_empty e he).elim)
    ((mem_oriented G x 2).mp (hL hs)).1 hfix hpos
  rw [hz]
  exact Submodule.zero_mem _

end MAP.Segment
