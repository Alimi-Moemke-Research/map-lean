/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ToughGraph
public import MAP.ElementaryCore
public import MAP.RevExchangeAllowed
import MAP.ContactBlock

/-!
# An allowed link in both graphs of Appendix A

In the block graph, Lemma 3.1 supplies a nontrivial cut all of whose
edges are allowed. Its pullback separates two original vertices, so an
allowed edge of the full graph crosses it. Since no free edge separates
two blocks, a paid label witnesses both adjacencies.
-/

@[expose] public section
namespace MAP

open Finset SimpleGraph Cslib.WeightedCut MAP.Contraction
open Cslib.Combinatorics.HamiltonianAndGallai

namespace Matching

variable {V : Type} [Fintype V] [DecidableEq V]
    {J : SimpleGraph V} [DecidableRel J.Adj]

theorem allowed_cut (hc : J.Connected)
    (hp : ∃ M, IsEdgeMatching J M ∧ matchedFinset M = univ) :
    ∃ S : Finset V, IsNonTrivialCut S ∧ ∀ y ∈ S, ∀ x ∉ S, J.Adj x y → Allowed J x y := by
  obtain ⟨i⟩ := hc.nonempty
  have hi : i ∉ gallaiD J := by
    intro hi
    obtain ⟨M,hm,hM⟩ := hp
    obtain ⟨N,hn,hN⟩ := (mem_gallaiD_iff J i).mp hi
    have hcard : (matchedFinset N).card < (matchedFinset M).card := by
      rw [hM]
      exact card_lt_card (ssubset_univ_iff.mpr fun h => hN (h.symm ▸ mem_univ i))
    rw [matchedFinset_card_eq_two_mul hn.1,matchedFinset_card_eq_two_mul hm,hn.2] at hcard
    have := matching_card_le_max J hm
    omega
  obtain ⟨A,C,D,F,H,hb,_,hF,hH,_,he,ha⟩ := RevExchange.allowed_edges_of_nonexposable hi
  obtain ⟨S,hS⟩ := card_pos.mp (he ▸ card_pos.mpr hF : 0 < H.card)
  have ho := Nat.odd_iff.mp (hb.odd S (hH hS))
  have hs : S.Nonempty := card_pos.mp (by omega)
  exact ⟨S,⟨hs,fun h => hb.avoids (hH hS) (h.symm ▸ mem_univ i)⟩,ha S hS⟩

/-- Connectedness of the allowed edges gives an allowed edge across every cut. -/
theorem allowed_crossing (hc : (allowedGraph J).Connected)
    {S : Finset V} (hS : IsNonTrivialCut S) :
    ∃ y ∈ S, ∃ x ∉ S, Allowed J x y := by
  by_contra! h
  refine hS.2 (Gallai.eq_univ_of_closed _ hc hS.1 ?_)
  intro y hy x hxy
  by_contra hx
  exact h y hy x hx hxy.symm

end Matching

namespace Network

open MAP.Matching

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq F]
    (G : Network V F E) (hm : G.FreeMatching)

/-- A single label e can represent the chosen edge of both matchings,
even if several paid labels have the same endpoints. -/
theorem common_link (hfull : (allowedGraph G.fullGraph).Connected)
    (hq : (G.blockGraph hm).Connected)
    (hp : ∃ M, IsEdgeMatching (G.blockGraph hm) M ∧ matchedFinset M = univ) :
    ∃ (e : E) (x y : V), G.paid e = s(x,y) ∧ G.blockOf hm x ≠ G.blockOf hm y ∧
      Allowed G.fullGraph x y ∧ Allowed (G.blockGraph hm) (G.blockOf hm x) (G.blockOf hm y) := by
  obtain ⟨S,hS,hallowed⟩ := allowed_cut hq hp
  obtain ⟨y,hy,x,hx,hxy⟩ := allowed_crossing hfull (nontrivial_lift _ (G.blockOf_surjective hm) hS)
  rw [mem_lift] at hy hx
  have hne : G.blockOf hm x ≠ G.blockOf hm y := fun h => hx (h.symm ▸ hy)
  have hadj : G.fullGraph.Adj x y := by
    obtain ⟨M,hM,he⟩ := hxy
    exact G.fullGraph.mem_edgeFinset.mp (hM.1.1 he)
  have hpaid : ∃ e, G.paid e = s(x,y) :=
    (G.fullGraph_adj_iff.mp hadj).resolve_left (mt (G.same_block_iff hm hadj.ne).mpr hne)
  obtain ⟨e,he⟩ := hpaid
  refine ⟨e,x,y,he,hne,hxy,hallowed _ hy _ hx ?_⟩
  exact (Endpoint.blockGraph_adj_iff G hm).mpr ⟨hne,e,by rw [he,Sym2.map_mk]⟩

end Network
end MAP
