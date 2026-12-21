/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BaseCase
public import MAP.Lift
public import MAP.EndpointCharge
public import MAP.BlockPayment
public import MAP.ClassEar
public import MAP.Iteration
public import MAP.RevEarBudget
public import MAP.RevExchangeFlexibility

/-!
# The structural approximation guarantee for matching augmentation

No LP vector is an input to any choice in this proof. The result asserts
existence of a single set of paid labels satisfying every comparison.
The running time of an encoded implementation is a separate assertion.
-/

@[expose] public section
namespace MAP.Network

open Finset MAP.Endpoint Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E U : Type} [Fintype V] [Fintype F] [Fintype E] [Fintype U]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] [DecidableEq U]
    (G : Network V F E) {K : SimpleGraph U} [DecidableRel K.Adj] {π : U → G.Block}

/-- The contact partition is chosen in the representative graph. The ear
in the endpoint graph joins the prescribed classes. Its visited blocks are
connected, so activating them pays for the purchase. -/
theorem paying_step (hm : G.FreeMatching) (hfull : G.Feasible univ)
    (o : Orientation G) (S : Finset F) (hK : IsFactorCritical K)
    (hπ : Function.Surjective π)
    (hadj : ∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ (G.blockGraph hm).Adj (π a) (π b))) :
    G.PayingStep hm o S K π := by
  intro A hA hne fc
  obtain ⟨v,hv⟩ : ∃ v, v ∉ A := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  obtain ⟨D,_,hD,sep,conn⟩ := G.inactive_component hm hv
  obtain ⟨T,ht,ht',pay⟩ := block_payment G A hm D hπ hadj hD sep conn hK hfull hA
  obtain ⟨a,ha,b,hb,L,es,hn,hr,he,hsub,hleft,hright⟩ :=
    class_ear G A hm D o S hA hfull hD sep conn fc T ht ht'
  refine ⟨L,es,hn,hr,he,?_⟩
  have gain := (hr.card_extension hn ∅).2
  have limit := card_le_univ (A ∪ (L.map fun x => x.1.val).toFinset)
  have length : L.length ≤ Fintype.card G.Block - A.card := by omega
  have drop := pay a ha b hb _ hsub hleft hright hr.visited_connected _ _ length
  unfold remainingCost
  rw [gain,← Nat.sub_sub]
  exact drop

/-- The structural part of Theorem 1.1. Every valid labelled instance
has a single feasible purchase whose cost is at most three halves of
the cost of every feasible LP vector. -/
theorem exists_goodOutput (hG : G.IsInstance) : ∃ Q : Finset E, G.GoodOutput Q := by
  have hn := hG.1
  have hf := G.free_count hG.2.1
  have hcard := G.card_block hG.2.1
  by_cases hm : 2 ≤ Fintype.card G.Block
  · obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card G.Block by omega)
    obtain ⟨D,_,_,hK,_,bound⟩ := RevEar.block_expansion G hG hm r
    obtain ⟨o⟩ := orientation_exists G hG.2.1
    obtain ⟨S,_,fc,_,flex⟩ := RevExchange.prepare_bound G {r} o (singleton_nonempty r) hG
    exact goodOutput_of_step hG r hK (RevEar.onto D) (RevEar.order D)
      (fun x hx => bound x (fun e => (hx.1 e).1) hx.2) fc flex
      (G.paying_step hG.2.1 hG.2.2 o S hK (RevEar.onto D)
        (RevEar.adjacent (G.blockGraph hG.2.1) D))
  · obtain ⟨P,_,hp,_⟩ := G.one_block hG (by omega)
    exact ⟨P,hp⟩

/-- The statement expanded into cuts and a comparison with an arbitrary
feasible vector. The paid set is chosen before the vector. -/
theorem three_halves (hG : G.IsInstance) :
    ∃ Q : Finset E, G.Feasible Q ∧
      ∀ x : E → ℝ, G.LPFeasible x → 2 * (Q.card : ℝ) ≤ 3 * ∑ e, x e :=
  G.exists_goodOutput hG

end MAP.Network
