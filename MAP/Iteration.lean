/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EarPayment
public import MAP.RevPotential
public import MAP.Protection
public import MAP.Visited
public import MAP.ContractEndpoint
import Mathlib.Tactic.Linarith

/-!
# Paying for a sequence of labelled ears

Keep the expansion, flags and orientations fixed. The potential is computed
on inactive representatives. A step extends the protected set of blocks and
pays for all of its new labels. The number of inactive blocks bounds the
number of iterations, even if an ear visits only one block.
-/

@[expose] public section
namespace MAP.Network

open Finset MAP.Matching MAP.Endpoint Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E U : Type} [Fintype V] [Fintype F] [Fintype E] [Fintype U]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] [DecidableEq U]
    {G : Network V F E} {hm : G.FreeMatching} {o : Orientation G} {S B : Finset F}
    {K : SimpleGraph U} [DecidableRel K.Adj] {π : U → G.Block}
    {A : Finset G.Block} {P : Finset E}

def remainingCost (K : SimpleGraph U) [DecidableRel K.Adj] (π : U → G.Block)
    (A : Finset G.Block) : ℕ :=
  potential K (univ.filter fun u => π u ∉ A) (Fintype.card G.Block - A.card)

/-- The graph-only choice needed at each nonterminal state. -/
def PayingStep (G : Network V F E) (hm : G.FreeMatching) (o : Orientation G)
    (S : Finset F) (K : SimpleGraph U) [DecidableRel K.Adj] (π : U → G.Block) : Prop :=
  ∀ A : Finset G.Block, A.Nonempty → A ≠ univ → IsFactorCritical (graph G A hm o S) →
    ∃ (L : List (Inactive G A × Bool)) (es : List E),
      (L.map Prod.fst).Nodup ∧ Realized G A hm o S none L es ∧ es.Nodup ∧
      remainingCost K π (A ∪ (L.map fun x => x.1.val).toFinset) + (L.length + 1) ≤
        remainingCost K π A

theorem buy_ears (step : G.PayingStep hm o S K π) (flags : S ⊆ B)
    (ha : A.Nonempty) (hfc : IsFactorCritical (graph G A hm o S))
    (h : G.GoodOn hm A P B) :
    ∃ Q : Finset E, P ⊆ Q ∧ G.Protected Q B ∧ Q.card ≤ P.card + remainingCost K π A := by
  suffices run : ∀ k : ℕ, ∀ {A : Finset G.Block} {P : Finset E},
      Fintype.card G.Block ≤ A.card + k → A.Nonempty →
      IsFactorCritical (graph G A hm o S) → G.GoodOn hm A P B →
      ∃ Q : Finset E, P ⊆ Q ∧ G.Protected Q B ∧ Q.card ≤ P.card + remainingCost K π A from
    run (Fintype.card G.Block) (Nat.le_add_left _ _) ha hfc h
  intro k
  induction k with
  | zero =>
    intro A P hk _ _ hp
    have hu : A = univ := eq_univ_of_card A (le_antisymm (card_le_univ A) (by omega))
    subst A
    exact ⟨P,Subset.rfl,protected_of_goodOn hp,Nat.le_add_right _ _⟩
  | succ k ih =>
    intro A P hk hA hc hp
    by_cases hu : A = univ
    · subst A
      exact ⟨P,Subset.rfl,protected_of_goodOn hp,Nat.le_add_right _ _⟩
    obtain ⟨L,es,hb,hr,hn,drop⟩ := step A hA hu hc
    let A' := A ∪ (L.map fun x => x.1.val).toFinset
    have hsub : A ⊆ A' := subset_union_left
    have hc' := factorCritical_mono G A A' hm o S hsub hc
    obtain ⟨cost,gain⟩ := hr.card_extension hb P
    have hk' : Fintype.card G.Block ≤ A'.card + k := by
      have hl := List.length_pos_of_ne_nil hr.nonempty
      unfold A'
      omega
    obtain ⟨Q,hq,hprotect,hcost⟩ := ih hk' (hA.mono hsub) hc'
      (goodOn_realized hp flags hr hn hb)
    refine ⟨Q,subset_union_left.trans hq,hprotect,?_⟩
    unfold A' at hcost
    omega

/-- Only the root's free edge and the flags need to be protected. -/
theorem root_protection (G : Network V F E) (hm : G.FreeMatching)
    (r : G.Block) (S : Finset F) :
    ∃ B, S ⊆ B ∧ B.card ≤ 1 + S.card ∧ G.GoodOn hm {r} ∅ B := by
  cases r with
  | inl f =>
    refine ⟨insert f S,subset_insert _ _,?_,G.goodOn_singleton hm _ _ _ ?_⟩
    · simpa only [Nat.add_comm] using card_insert_le f S
    · intro g h
      obtain rfl := Sum.inl.inj h
      exact mem_insert_self _ _
  | inr v =>
    exact ⟨S,Subset.rfl,Nat.le_add_left _ _,G.goodOn_singleton hm _ _ _ (by simp)⟩

/-- Turn the two preparations and the step rule into a single output.
All choices precede the universally quantified LP vector. -/
theorem goodOutput_of_step (hG : G.IsInstance) (r : G.Block)
    (hK : IsFactorCritical K) (hπ : Function.Surjective π)
    {z : ℕ} (size : Fintype.card U = Fintype.card G.Block + z)
    (copies : ∀ x : E → ℝ, G.LPFeasible x →
      (z : ℝ) ≤ (∑ e, x e) - Fintype.card G.Block + 1)
    (hc : IsFactorCritical (graph G {r} hm o S))
    (flex : ∀ x : E → ℝ, G.LPFeasible x →
      (S.card : ℝ) ≤ (∑ e, x e) - Fintype.card G.Block)
    (step : G.PayingStep hm o S K π) :
    ∃ Q : Finset E, G.GoodOutput Q := by
  obtain ⟨B,hSB,hB,hstart⟩ := G.root_protection hm r S
  obtain ⟨P,_,hp,hcost⟩ := buy_ears step hSB (singleton_nonempty r) hc hstart
  obtain ⟨Q,_,hq,hfeas⟩ := G.repair hG.2.2 hp
  have hpos : 1 ≤ Fintype.card G.Block := Fintype.card_pos_iff.mpr ⟨r⟩
  have hs : (univ.filter fun u => π u ∉ ({r} : Finset G.Block)) ≠ univ := by
    obtain ⟨a,ha⟩ := hπ r
    intro he
    have hu : a ∈ univ.filter (fun u => π u ∉ ({r} : Finset G.Block)) := by rw [he]; exact mem_univ _
    exact (mem_filter.mp hu).2 (mem_singleton.mpr ha)
  have init := MAP.Revised.initial_potential hK hs size hpos
  simp only [remainingCost,card_singleton,card_empty,Nat.zero_add] at hcost
  have ears : 2 * P.card + 3 ≤ 3 * Fintype.card G.Block + z := by omega
  refine ⟨Q,hfeas,?_⟩
  intro x hx
  have bound := combine_budgets (copies x hx) (flex x hx) ears hB
  have hq' : (Q.card : ℝ) ≤ ((P.card + B.card : ℕ) : ℝ) := by exact_mod_cast hq
  linarith only [hq',bound]

end MAP.Network
