/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.FirstPaymentEars
public import MAP.FirstCycle
public import MAP.CommonLink
public import MAP.Elementary
public import MAP.ForestEndpoint
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Strict ear bound from the two component inequalities

With odd block count no copies are needed and the root can be repaired.
With even block count one copy suffices. An unmatched root requires no
repair. If every vertex is matched, an alternating cycle containing a
common allowed link protects the root before we start buying ears.
-/

@[expose] public section
namespace MAP.Network

open Finset MAP.Matching MAP.Endpoint MAP.Forest
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E U : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E)
    {hm : G.FreeMatching} {o : Orientation G}

omit [DecidableEq F] in
theorem connected_of_instance (hG : G.IsInstance) : G.fullGraph.Connected := by
  apply G.fullGraph_connected hG.1 (x := fun _ => 1)
  refine ⟨fun _ => ⟨zero_le_one,le_rfl⟩,fun S hS => ?_⟩
  have hc := hG.2.2 S hS
  rw [inter_univ] at hc
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hc

/-- A root and its copies fit the strict bound if the number of copies
plus twice the number of possible repairs is at most two. -/
theorem strict_root [Fintype U] [DecidableEq U] {K : SimpleGraph U} [DecidableRel K.Adj]
    {π : U → G.Block} {r : G.Block} {z : ℕ} {B : Finset F}
    (hG : G.IsInstance) (hK : IsFactorCritical K) (hπ : Function.Surjective π)
    (size : Fintype.card U = Fintype.card G.Block + z)
    (step : G.PayingStep hm o ∅ K π)
    (hc : IsFactorCritical (graph G {r} hm o ∅)) (hstart : G.GoodOn hm {r} ∅ B)
    (budget : z + 2 * B.card ≤ 2) :
    ∃ Q : Finset E, G.Feasible Q ∧ 2 * Q.card + 1 ≤ 3 * Fintype.card G.Block := by
  obtain ⟨P,_,hp,hcost⟩ := buy_ears step (empty_subset _) (singleton_nonempty r) hc hstart
  obtain ⟨Q,_,hq,hfeas⟩ := G.repair hG.2.2 hp
  have hpos : 1 ≤ Fintype.card G.Block := Fintype.card_pos_iff.mpr ⟨r⟩
  have hs : (univ.filter fun u => π u ∉ ({r} : Finset G.Block)) ≠ univ := by
    obtain ⟨a,ha⟩ := hπ r
    intro he
    have hu : a ∈ univ.filter (fun u => π u ∉ ({r} : Finset G.Block)) := by
      rw [he]
      exact mem_univ _
    exact (mem_filter.mp hu).2 (mem_singleton.mpr ha)
  have init := MAP.Revised.initial_potential hK hs size hpos
  simp only [remainingCost,card_singleton,card_empty,Nat.zero_add] at hcost
  exact ⟨Q,hfeas,by omega⟩

/-- A strict bound for a perfect free matching and an even block count. -/
theorem strict_even_matched (hG : G.IsInstance) (ht : Tough G.fullGraph)
    (htQ : Tough (G.blockGraph hm)) (he : Even (Fintype.card G.Block))
    (hfull : ∀ v, ∃ f, v ∈ G.free f)
    (hfc : ∀ A : Finset G.Block, A.Nonempty → IsFactorCritical (graph G A hm o ∅)) :
    ∃ Q : Finset E, G.Feasible Q ∧ 2 * Q.card + 2 ≤ 3 * Fintype.card G.Block := by
  have hc := G.connected_of_instance hG
  have hcQ := G.blockGraph_connected hm hG
  have hev : Even (Fintype.card V) := by
    obtain ⟨M,hM,hcov⟩ := fullGraph_matchable hm hfull
    exact ⟨M.card, by rw [← two_mul,← matchedFinset_card_eq_two_mul hM,hcov,card_univ]⟩
  obtain ⟨e,x,y,hxy,hne,hfullLink,hblockLink⟩ :=
    G.common_link hm (ht.allowed_connected hc hev) hcQ (htQ.perfect hcQ he)
  obtain ⟨M,hM,hcov,hMxy⟩ := (ht.allowed_iff hc hev).mp hfullLink
  obtain ⟨N,hN,hcovN,hNxy⟩ := (htQ.allowed_iff hcQ he).mp hblockLink
  obtain ⟨A,P,hx,hy,_,hg,hsize⟩ :=
    first_cycle hm hfull hM hcov hxy hne (by rwa [hxy])
  obtain ⟨Q,_,hq,hbound⟩ := G.first_ears hG htQ hN hcovN hNxy hx hy hsize.le hg
    (hfc A ⟨_,hx⟩)
  exact ⟨Q,hq,hbound⟩

theorem strict_of_scattering (hG : G.IsInstance) {J : SimpleGraph V}
    (hj : J ≤ G.fullGraph) (ht : Scattering J) (htQ : Tough (G.blockGraph hm)) :
    ∃ Q : Finset E, G.Feasible Q ∧ 2 * Q.card + 1 ≤ 3 * Fintype.card G.Block := by
  obtain ⟨o⟩ := orientation_exists G hm
  have hfc (A : Finset G.Block) (ha : A.Nonempty) :=
    critical_of_scattering G A hm o ha hG.2.2 hj ht
  have hc := G.blockGraph_connected hm hG
  rcases Nat.even_or_odd (Fintype.card G.Block) with he | ho
  · by_cases hfull : ∀ v, ∃ f, v ∈ G.free f
    · obtain ⟨Q,hq,hbound⟩ :=
        G.strict_even_matched hG (ht.tough hj) htQ he hfull hfc
      exact ⟨Q,hq,by omega⟩
    push Not at hfull
    obtain ⟨v,hv⟩ := hfull
    let r : G.Block := .inr ⟨v,hv⟩
    have hK := Twins.double_critical htQ hc he r
    have hπ : Function.Surjective (Twins.project r 1) := fun b => ⟨Twins.orig 1 b,rfl⟩
    have step := G.paying_step hm hG.2.2 o ∅ hK hπ (fun _ _ => Iff.rfl)
    exact G.strict_root (z := 1) (B := ∅) hG hK hπ (by simp) step
      (hfc _ (singleton_nonempty r)) (G.goodOn_singleton hm r ∅ ∅ (by simp [r])) (by simp)
  · obtain ⟨r⟩ := hc.nonempty
    have hK := htQ.factorCritical hc ho
    have hπ : Function.Surjective (id : G.Block → G.Block) := Function.surjective_id
    have step := G.paying_step hm hG.2.2 o ∅ hK hπ (by
      intro a b
      exact ⟨fun h => ⟨h.ne,.inr h⟩,fun h => h.2.resolve_left h.1⟩)
    obtain ⟨B,_,hB,hstart⟩ := G.root_protection hm r ∅
    rw [card_empty] at hB
    exact G.strict_root (z := 0) hG hK hπ rfl step
      (hfc _ (singleton_nonempty r)) hstart (by omega)

end MAP.Network
