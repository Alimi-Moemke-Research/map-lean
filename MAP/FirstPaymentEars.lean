/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.FirstPaymentTough
public import MAP.MainBound

/-!
# Completing a purchase after the first alternating cycle

The initial cycle already protects its free edges. With no flags,
subsequent ears preserve protection without any repairs.
-/

@[expose] public section
namespace MAP.Network

open Finset MAP.Matching MAP.Endpoint Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) {hm : G.FreeMatching} {o : Orientation G}
    {M : Finset (Sym2 G.Block)} {r b : G.Block} {A : Finset G.Block} {P : Finset E}

theorem first_ears (hG : G.IsInstance) (ht : Tough (G.blockGraph hm))
    (hmM : IsEdgeMatching (G.blockGraph hm) M) (hc : matchedFinset M = univ)
    (he : s(r,b) ∈ M) (hr : r ∈ A) (hb : b ∈ A) (hp : P.card ≤ A.card)
    (hg : G.GoodOn hm A P ∅) (hfc : IsFactorCritical (graph G A hm o ∅)) :
    ∃ Q : Finset E, P ⊆ Q ∧ G.Feasible Q ∧ 2 * Q.card + 2 ≤ 3 * Fintype.card G.Block := by
  have heven : Even (Fintype.card G.Block) := by
    refine ⟨M.card,?_⟩
    rw [← two_mul,← matchedFinset_card_eq_two_mul hmM,hc,card_univ]
  have hK := Twins.double_critical ht (G.blockGraph_connected hm hG) heven r
  have hπ : Function.Surjective (Twins.project r 1) := fun v => ⟨Twins.orig 1 v,rfl⟩
  have step := G.paying_step hm hG.2.2 o ∅ hK hπ (fun _ _ => Iff.rfl)
  obtain ⟨Q,hsub,hq,hcost⟩ := buy_ears step (empty_subset _) ⟨r,hr⟩ hfc hg
  refine ⟨Q,hsub,fun S hS => by simpa using hq S hS,?_⟩
  have bound := Twins.first_payment hmM hc he hr hb
  unfold remainingCost at hcost
  omega

end MAP.Network
