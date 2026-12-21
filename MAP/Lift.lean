/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LiftRuns
public import MAP.LiftGraph
public import MAP.EarDecomposition
public import MAP.Recursion

/-!
# Lifting a true-twin expansion and completing Theorem 4.1

The root of the quotient ear decomposition is a marked representative.
We replace it by the expansion of the contracted shore. Each subsequent
step uses at most as many vertices as the ear has internal vertices.
-/

@[expose] public section
open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

namespace MAP.Lift

variable {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    {K : SimpleGraph W} [DecidableRel K.Adj]
    {H : SimpleGraph (Index U W)} [DecidableRel H.Adj] {marked : W → Prop}

structure Built (H : SimpleGraph (Index U W)) [DecidableRel H.Adj] (marked : W → Prop)
    (A : Finset W) (S : Finset (Index U W)) : Prop where
  critical : IsFactorCritical (H.induce (S : Set (Index U W)))
  inside : ∀ u, inner u ∈ S
  outside : ∀ w ∈ A, ¬ marked w → outer w ∈ S
  fresh : ∀ w ∉ A, Fresh S w
  size : S.card + 1 ≤ Fintype.card U + A.card

omit [Fintype W] in
theorem initial {r : W} (hr : marked r)
    (hi : IsFactorCritical (H.induce (↑(univ.image inner : Finset (Index U W)) :
        Set (Index U W)))) : Built H marked {r} (univ.image inner) := by
  refine ⟨hi,fun u => mem_image.mpr ⟨u,mem_univ _,rfl⟩,?_,?_,?_⟩
  · intro w hw
    obtain rfl := mem_singleton.mp hw
    exact fun h => (h hr).elim
  · intro w _
    simp [Fresh,inner,outer,pad]
  · rw [card_singleton]
    exact Nat.add_le_add_right (card_image_le.trans (card_univ.le)) _

theorem Built.step (sp : Space K marked H) {A A' : Finset W}
    {M : Finset (Sym2 W)} {S : Finset (Index U W)}
    (hm : IsEdgeMatching K M) (h : EarStep K M A A') (old : Built H marked A S) :
    ∃ T, Built H marked A' T := by
  obtain ⟨a,ha,b,hb,L,hp,hd,hn,he,_,_,rfl⟩ := h.chain hm
  have seen : ∀ w ∈ A, outer w ∈ S ∨ marked w := by
    intro w hw
    by_cases hmw : marked w
    · exact Or.inr hmw
    · exact Or.inl (old.outside w hw hmw)
  have fresh : ∀ w ∈ L, Fresh S w := fun w hw =>
    old.fresh w (disjoint_right.mp hd (List.mem_toFinset.mpr hw))
  obtain ⟨T,ht,hst,hout,hnew,hc⟩ :=
    lift_ear sp old.critical old.inside (seen _ ha) (seen _ hb) hp he fresh hn
  refine ⟨T,ht,fun u => hst (old.inside u),?_,?_,?_⟩
  · intro w hw hmw
    rcases mem_union.mp hw with hx | hx
    · exact hst (old.outside w hx hmw)
    · exact hout w (List.mem_toFinset.mp hx) hmw
  · intro w hw
    simp only [mem_union,List.mem_toFinset,not_or] at hw
    exact hnew _ hw.2 (old.fresh w hw.1)
  · rw [card_union_of_disjoint hd,List.toFinset_card_of_nodup hn]
    have := old.size
    omega

theorem build (sp : Space K marked H) (hK : IsFactorCritical K) {r : W}
    (hr : marked r)
    (hi : IsFactorCritical (H.induce (↑(univ.image inner : Finset (Index U W)) :
        Set (Index U W)))) : ∃ S, Built H marked univ S := by
  obtain ⟨M,hm,path⟩ := (factorCritical_iff_ear_decomposition r).mp hK
  generalize (univ : Finset W) = A at path ⊢
  induction path with
  | refl => exact ⟨_,initial hr hi⟩
  | tail _ h ih =>
    obtain ⟨_,hs⟩ := ih
    exact hs.step sp hm h

end MAP.Lift

namespace MAP.Twins
open MAP.Lift

/-- Restricting the lift to the vertices actually used gives exactly
the true-twin adjacency relation on the projected graph. -/
theorem finish {V T : Type} [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]
    {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph T} [DecidableRel H.Adj]
    (π : T → V) (S : Finset T) {n : ℕ}
    (hS : IsFactorCritical (H.induce (S : Set T)))
    (hs : ∀ v, ∃ t ∈ S, π t = v)
    (adj : ∀ a b, H.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ G.Adj (π a) (π b)))
    (hcard : S.card ≤ Fintype.card V + n) : Expandable G univ n := by
  refine ⟨↥S, inferInstance, inferInstance, H.induce (S : Set T), inferInstance,
    fun t => π t.val,hS,?_,?_,?_⟩
  · apply eq_univ_of_forall
    intro v
    obtain ⟨t,ht,he⟩ := hs v
    exact mem_image.mpr ⟨⟨t,ht⟩,mem_univ _,he⟩
  · intro a b
    change H.Adj a.val b.val ↔ _
    rw [adj]
    simp only [ne_eq,Subtype.val_inj]
  · rwa [Fintype.card_coe,card_univ]

/-- Lemma 5.1. Copy budgets add under lifting through a contraction. -/
theorem liftExpansion : LiftExpansion := by
  intro V _ _ G _ X c d hx _ localExp quotientExp
  obtain ⟨x,_⟩ := hx
  obtain ⟨U,finU,decU,J,dJ,π,hJ,hπ,hπGraph,hu⟩ := localExp
  obtain ⟨W,finW,decW,K,dK,q,hK,hq,hqGraph,hw⟩ := quotientExp
  have sur : Function.Surjective q := by
    intro b
    obtain ⟨a,_,ha⟩ := mem_image.mp (show b ∈ univ.image q by rw [hq]; exact mem_univ _)
    exact ⟨a,ha⟩
  obtain ⟨r,hr⟩ := sur none
  obtain ⟨S,hS⟩ := build (graph_space G π q x hπ hqGraph) hK (r := r) hr
    (inner_critical G π q x hJ hπGraph)
  refine finish (MAP.Lift.project π q x) S hS.critical ?_ (fun _ _ => graph_adj G π q x) ?_
  · intro v
    by_cases hv : v ∈ X
    · obtain ⟨u,_,huv⟩ := mem_image.mp (show v ∈ univ.image π by rwa [hπ])
      exact ⟨inner u,hS.inside u,huv⟩
    · obtain ⟨w,hwv⟩ := sur (some ⟨v,hv⟩)
      have hout := hS.outside w (mem_univ _) (by simp [hwv])
      exact ⟨outer w,hout,project_outer π q x hwv⟩
  · have hb := hS.size
    rw [card_univ] at hb hw
    have := Mass.card_quotient X
    omega

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Theorem 4.1 for a connected simple graph. -/
theorem expansion (conn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ n, Expandable G univ n ∧ Budget G n :=
  expansion_of_lift liftExpansion conn hn

/-- Theorem 4.1 on the block graph with a single witness for all feasible weights. -/
theorem block_expansion
    {F E : Type} [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    (N : Network V F E) (hN : N.IsInstance) (hm : 2 ≤ Fintype.card N.Block) :
    ∃ (U : Type) (_f : Fintype U) (_d : DecidableEq U) (K : SimpleGraph U)
      (_k : DecidableRel K.Adj) (π : U → N.Block) (Z : ℕ),
      IsFactorCritical K ∧ Function.Surjective π ∧
      (∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ (N.blockGraph hN.2.1).Adj (π a) (π b))) ∧
      Fintype.card U = Fintype.card N.Block + Z ∧
      Fintype.card U + 1 ≤ 2 * Fintype.card N.Block ∧
      ∀ x : E → ℝ, (∀ e, 0 ≤ x e) → N.CutBounds x →
        (Z : ℝ) ≤ (∑ e, x e) - Fintype.card N.Block + 1 :=
  block_expansion_of_lift liftExpansion N hN hm

end MAP.Twins
