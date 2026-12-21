/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevExchangeAllowed
public import MAP.Flexibility

/-!
# The sink of the free matching

In a graph with a fixed near-perfect matching, the assigned
components are exactly the exposable components away from the root.
The sink supplies all the data used in the existing cut accounting.
The minimality field of that interface follows from exchange.
-/

@[expose] public section
namespace MAP.RevExchange

open Finset MAP.Separator MAP.Matching MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [DecidableEq V] {F : Finset V}

/-- For a proper nonempty subset S of F, delete a vertex of S and a
component with a neighbor in F outside S. The inverse exchange sends
every component confined to S into the remaining vertices of S. -/
theorem minimal_of_exchange {K : Type*} [DecidableEq K]
    {D : Finset K} {N : K → Finset V} (hne : F.Nonempty)
    (ht : (confined D N F).card = F.card)
    (hn : ∀ a ∈ F, ∃ L ∈ confined D N F, a ∈ N L)
    (hx : Exchanges N F (confined D N F)) : Minimal D N F := by
  refine ⟨hne,ht.ge,?_⟩
  intro S hs hS
  obtain ⟨u,hu⟩ := hs
  obtain ⟨a,ha,ha'⟩ := (ssubset_iff_of_subset hS.1).mp hS
  obtain ⟨L,hL,haL⟩ := hn a ha
  obtain ⟨g,hg⟩ := hx u (hS.1 hu) L hL
  have sub : confined D N S ⊆ (confined D N F).erase L := by
    intro K hK
    obtain ⟨hd,hk⟩ := mem_filter.mp hK
    exact mem_erase.mpr ⟨fun e => ha' (hk (e ▸ haL)),mem_filter.mpr ⟨hd,hk.trans hS.1⟩⟩
  let j : ↥(confined D N S) → ↥((confined D N F).erase L) := fun K => ⟨_,sub K.property⟩
  have hm (K : ↥(confined D N S)) : (g.symm (j K)).val ∈ S.erase u := by
    have h := hg (g.symm (j K))
    rw [g.apply_symm_apply] at h
    exact mem_erase.mpr ⟨(mem_erase.mp (g.symm (j K)).property).1,
      (mem_filter.mp K.property).2 h⟩
  let p : ↥(confined D N S) → ↥(S.erase u) := fun K => ⟨_,hm K⟩
  have hi : Function.Injective p := by
    intro K K' he
    have hv := congrArg Subtype.val he
    have e : j K = j K' := g.symm.injective (Subtype.ext hv)
    have heq := congrArg Subtype.val e
    exact Subtype.ext heq
  exact lt_of_le_of_lt (card_le_card_of_injective hi) (card_lt_card (erase_ssubset hu))

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} {r : V} {D : Finset (Finset V)}

/-- Select a sink of the assignment given by the fixed matching.
All components confined to its separator vertices are in the sink,
since each such component must be assigned to one of these vertices. -/
theorem charge_set_exists (conn : G.Connected) (hn : ¬ IsFactorCritical G)
    (hM : IsEdgeMatching G M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hm : r ∉ matchedFinset M) :
    ∃ D F, ChargeSet G M r D F ∧ Exchanges (neighborhood G) F (confined D (neighborhood G) F) := by
  have hr := (mem_gallaiD_iff G r).mpr ⟨M,near_perfect_edge_max hM hone,hm⟩
  let R := iterInducedNbh G (gallaiD G) (gallaiD G).card {r}
  have hR : R ∈ inducedCompFinsets G (gallaiD G) := mem_image.mpr ⟨r,hr,rfl⟩
  have hrR : r ∈ R := subset_iterInducedNbh G _ _ _ (mem_singleton_self _)
  let D := (inducedCompFinsets G (gallaiD G)).erase R
  have hsub : D ⊆ inducedCompFinsets G (gallaiD G) := erase_subset _ _
  have havoid (L : Finset V) (hL : L ∈ D) : r ∉ L :=
    disjoint_left.mp (Gallai.pairwise_components G _ hR (hsub hL)
      (Ne.symm (mem_erase.mp hL).1)) hrR
  obtain ⟨f,hf⟩ := gallai_root_assignment hM hone hR hrR hm
  have hcount : D.card = (gallaiA G).card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr f.symm
  have hd (L) (hL : L ∈ D) : Disjoint (gallaiA G) L :=
    (gallai_partition_props G).disjoint_DA.symm.mono_right
      (mem_inducedCompFinsets_props G _ (hsub hL)).subset
  have hN (L) (hL : L ∈ D) : neighborhood G L ⊆ gallaiA G := by
    intro x hx
    obtain ⟨hx',v,hv,hxv⟩ := mem_neighborhood.mp hx
    exact Gallai.exits G (hsub hL) hv hx' hxv.symm
  have ha := Gallai.separator_nonempty G conn hn hM hone
  obtain ⟨F,hF,H,hH,hne,hout,⟨g,hg⟩,hx⟩ := select_matching hM ha hd hN f f.injective hf
  have hh : H.card = F.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr g.symm
  have hle : H ⊆ confined D (neighborhood G) F :=
    fun L hL => mem_filter.mpr ⟨hH hL,hout L hL⟩
  have hlarge : F.card ≤ (confined D (neighborhood G) F).card :=
    hh.ge.trans (card_le_card hle)
  obtain ⟨ht,he,hcl⟩ := gallai_confined_assignment hM hone hm
    ((filter_subset _ _).trans hsub) (fun L hL => havoid L (mem_filter.mp hL).1)
    hlarge confined_exits
  have eq := eq_of_subset_of_card_le hle (ht.trans hh.symm).le
  rw [eq] at hx
  have hadj (a) (ha : a ∈ F) : ∃ L ∈ confined D (neighborhood G) F, a ∈ neighborhood G L := by
    obtain ⟨w,hw,haw⟩ := hg ⟨a,ha⟩
    have hL := (g ⟨a,ha⟩).property
    exact ⟨_,hle hL,mem_neighborhood.mpr ⟨disjoint_left.mp (hd _ (hH hL)) (hF ha),
      w,hw,G.mem_edgeFinset.mp (hM.1 haw)⟩⟩
  refine ⟨D,F,⟨hn,hsub,havoid,hF,minimal_of_exchange hne ht hadj hx,hcount,?_,ht,he,hcl⟩,hx⟩
  intro L hL
  obtain ⟨a,ea⟩ := f.surjective ⟨L,hL⟩
  obtain ⟨w,hw,hwa⟩ := hf a
  rw [ea] at hw
  exact ⟨a.val,mem_neighborhood.mpr ⟨disjoint_left.mp (hd _ hL) a.property,
    w,hw,G.mem_edgeFinset.mp (hM.1 hwa)⟩⟩

end MAP.RevExchange
