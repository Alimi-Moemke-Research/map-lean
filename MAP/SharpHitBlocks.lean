/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SharpHitCore
import MAP.ForestPaths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Counting the blocks at a designated boundary

Each medium label leaving a designated shore is incident to one block
inside it. Two nested marked shores with disjoint label boundaries cannot
charge the same block. When a mark sees fewer than three blocks, the cut
of one block or of one endpoint has excess greater than the threshold,
unless the whole mark consists of a single unmatched vertex.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Cslib.Multigraph MAP.EvenCuts

variable {V F E : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : Network V F E} {x : E → ℝ} {t : ℝ} {A : Finset E} {S T : Finset V}

def sourceBlocks (G : Network V F E) (x : E → ℝ) (t : ℝ) (S : Finset V) : Finset G.Block :=
  univ.filter fun b => G.blockVertices b ⊆ S ∧
    (boundary G x t S ∩ edgeCut G.paid (G.blockVertices b)).Nonempty

@[simp] theorem mem_sourceBlocks {b : G.Block} :
    b ∈ sourceBlocks G x t S ↔ G.blockVertices b ⊆ S ∧
      (boundary G x t S ∩ edgeCut G.paid (G.blockVertices b)).Nonempty := by
  simp [sourceBlocks]

theorem Designated.source (hS : Designated G x t A S)
    (hm : G.FreeMatching) {e : E} (he : e ∈ boundary G x t S) :
    ∃ b ∈ sourceBlocks G x t S, e ∈ edgeCut G.paid (G.blockVertices b) := by
  obtain ⟨v,hv,w,hw,heq⟩ := mem_edgeCut.mp (mem_inter.mp he).1
  let b := G.blockOf hm v
  have hvb : v ∈ G.blockVertices b := (G.mem_blockVertices hm).mpr rfl
  have hsub : G.blockVertices b ⊆ S := by
    intro u hu
    by_cases h : v = u
    · exact h ▸ hv
    obtain ⟨f,hf⟩ := (G.same_block_iff hm h).mp ((G.mem_blockVertices hm).mp hu).symm
    by_contra hn
    have hc : f ∈ edgeCut G.free S :=
      mem_edgeCut.mpr ⟨v,hv,u,mem_compl.mpr hn,hf⟩
    rw [hS.empty_free] at hc
    exact notMem_empty _ hc
  have hcut : e ∈ edgeCut G.paid (G.blockVertices b) :=
    mem_edgeCut.mpr ⟨v,hvb,w,mem_compl.mpr (fun h => mem_compl.mp hw (hsub h)),heq⟩
  exact ⟨b,mem_sourceBlocks.mpr ⟨hsub,⟨e,mem_inter.mpr ⟨he,hcut⟩⟩⟩,hcut⟩

theorem Designated.source_nonempty (hS : Designated G x t A S)
    (hm : G.FreeMatching) : (sourceBlocks G x t S).Nonempty := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (boundary G x t S).card by rw [hS.2.2.1]; decide)
  obtain ⟨b,hb,_⟩ := hS.source hm he
  exact ⟨b,hb⟩

theorem sources_disjoint_nested (hsub : T ⊆ S)
    (hd : Disjoint (boundary G x t S) (boundary G x t T)) :
    Disjoint (sourceBlocks G x t S) (sourceBlocks G x t T) := by
  refine disjoint_left.mpr fun b hs ht => ?_
  obtain ⟨_,e,he⟩ := mem_sourceBlocks.mp hs
  obtain ⟨hes,heb⟩ := mem_inter.mp he
  have hb : e ∈ boundary G x t (G.blockVertices b) :=
    mem_inter.mpr ⟨heb,(mem_inter.mp hes).2⟩
  exact disjoint_left.mp hd hes (boundary_interval (mem_sourceBlocks.mp ht).1 hsub
    (mem_inter.mpr ⟨hb,hes⟩))

private theorem double_source {B : Type} (hS : Designated G x t A S)
    (K : Finset B) (U : B → Finset V) (hk : K.card < 3)
    (hcover : ∀ e ∈ boundary G x t S, ∃ b ∈ K, e ∈ edgeCut G.paid (U b)) :
    ∃ b ∈ K, 2 ≤ (boundary G x t S ∩ edgeCut G.paid (U b)).card := by
  let C := fun b => boundary G x t S ∩ edgeCut G.paid (U b)
  have hc : boundary G x t S ⊆ K.biUnion C := by
    intro e he
    obtain ⟨b,hb,hm⟩ := hcover e he
    exact mem_biUnion.mpr ⟨b,hb,mem_inter.mpr ⟨he,hm⟩⟩
  by_contra! h
  have h1 : (boundary G x t S).card ≤ K.card := by
    refine (card_le_card hc).trans (card_biUnion_le.trans ?_)
    simpa using sum_le_sum (s := K) (f := fun b => (C b).card)
      (g := fun _ => 1) (fun b hb => (show (C b).card ≤ 1 from Nat.le_of_lt_succ (h b hb)))
  rw [hS.2.2.1] at h1
  exact hk.not_ge h1

private theorem pair_excess (hm : G.FreeMatching) (hx : G.LPFeasible x) (f : F) :
    ((edgeCut G.free (G.blockVertices (.inl f))).card : ℝ) +
      (∑ e ∈ edgeCut G.paid (G.blockVertices (.inl f)), x e) ≤
      2 + ∑ v ∈ G.blockVertices (.inl f), G.excess x v := by
  have hempty : edgeCut G.free (G.blockVertices (.inl f)) = ∅ := by
    refine eq_empty_of_forall_notMem fun g hg => ?_
    obtain ⟨u,hu,v,hv,hg⟩ := mem_edgeCut.mp hg
    have h : G.blockOf hm u = G.blockOf hm v := by
      have hh := G.blockOf_free hm g
      rwa [hg,Sym2.map_mk,Sym2.mk_isDiag_iff] at hh
    exact mem_compl.mp hv ((G.mem_blockVertices hm).mpr
      (h.symm.trans ((G.mem_blockVertices hm).mp hu)))
  rw [hempty,card_empty,Nat.cast_zero,zero_add]
  obtain ⟨a,b,hab,he⟩ := card_eq_two.mp (G.card_blockVertices_pair f)
  have hon (v : V) (hv : v ∈ ({a,b} : Finset V)) :
      ((edgeCut G.free {v}).card : ℝ) = 1 := by
    rw [← he,G.mem_blockVertices hm,G.blockOf_eq_pair hm] at hv
    rw [Forest.singleton_cut _ G.free_loopless]
    have h : 0 < (incidence G.free v).card :=
      card_pos.mpr ⟨f,mem_incidence.mpr ⟨hv,G.free_loopless f⟩⟩
    exact_mod_cast (show (incidence G.free v).card = 1 by have := hm v; omega)
  have hsub : edgeCut G.paid {a,b} ⊆ edgeCut G.paid {a} ∪ edgeCut G.paid {b} := by
    intro e he
    obtain ⟨v,hv,w,hw,he⟩ := mem_edgeCut.mp he
    simp only [mem_cut_of_eq he,mem_union,mem_singleton]
    simp only [mem_insert,mem_singleton,mem_compl] at hv hw
    tauto
  have hmass := sum_le_sum_of_subset_of_nonneg hsub (f := x) (fun e _ _ => (hx.1 e).1)
  have hn : 0 ≤ ∑ e ∈ edgeCut G.paid {a} ∩ edgeCut G.paid {b}, x e :=
    sum_nonneg fun e _ => (hx.1 e).1
  rw [he,sum_pair hab,Network.excess,Network.excess,hon a (by simp),hon b (by simp)]
  linarith only [hmass,hn,sum_union_inter (s₁ := edgeCut G.paid {a})
    (s₂ := edgeCut G.paid {b}) (f := x)]

theorem Designated.source_charge (hS : Designated G x t A S)
    (hi : G.IsInstance) (hx : G.LPFeasible x) (ht' : t ≤ 1 / 4) :
    3 ≤ (sourceBlocks G x t S).card ∨ (∃ v, S = {v}) ∨
      ∃ b ∈ sourceBlocks G x t S, t < ∑ v ∈ G.blockVertices b, G.excess x v := by
  by_cases hc : 3 ≤ (sourceBlocks G x t S).card
  · exact .inl hc
  obtain ⟨b,hb,h2⟩ := double_source hS _ G.blockVertices (lt_of_not_ge hc)
    (fun _ he => hS.source hi.2.1 he)
  have hsub := (mem_sourceBlocks.mp hb).1
  by_cases he : G.blockVertices b = S
  · by_cases hs : ∃ v, S = {v}
    · exact .inr (.inl hs)
    have hcard : S.card < 3 := by
      rw [← he]
      cases b <;> simp
    have hcover (e : E) (he : e ∈ boundary G x t S) : ∃ v ∈ S, e ∈ edgeCut G.paid {v} := by
      obtain ⟨v,hv,w,hw,h⟩ := mem_edgeCut.mp (mem_inter.mp he).1
      refine ⟨v,hv,mem_edgeCut.mpr ⟨v,mem_singleton_self _,w,mem_compl.mpr ?_,h⟩⟩
      intro hw'
      exact mem_compl.mp hw ((mem_singleton.mp hw').symm ▸ hv)
    obtain ⟨v,hv,hv2⟩ := double_source hS S (fun v => {v}) hcard hcover
    have hlt : ({v} : Finset V) ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨singleton_subset_iff.mpr hv,fun h => hs ⟨v,h.symm⟩⟩
    have hlarge := hS.force_cut hx ht' hlt hv2
    have hvex : t < G.excess x v := by unfold Network.excess; linarith only [hlarge]
    refine .inr (.inr ⟨b,hb,?_⟩)
    rw [he]
    exact hvex.trans_le (single_le_sum (fun w _ => G.excess_nonneg hi.1 hx.2 w) hv)
  · have hlarge := hS.force_cut hx ht' (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,he⟩) h2
    refine .inr (.inr ⟨b,hb,?_⟩)
    cases b with
    | inl f => linarith only [hlarge,pair_excess hi.2.1 hx f]
    | inr v =>
      rw [Network.blockVertices] at hlarge ⊢
      rw [sum_singleton,Network.excess]
      linarith only [hlarge]

end MAP.Sparse
