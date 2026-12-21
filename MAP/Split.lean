/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.GallaiConnected
public import MAP.EarDecomposition

/-!
# Splitting the root of a factor-critical graph

Every matching missing just one vertex lifts to a matching missing
two vertices after the split. Each vertex is missed by such a lift.
Gallai–Edmonds supplies a vertex covered by every maximum matching
in the connected split graph of even order. Consequently a maximum
matching has one more edge than the lifted matchings.
-/

@[expose] public section
namespace MAP.Matching
open Finset SimpleGraph Cslib.Combinatorics.HamiltonianAndGallai

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {J : SimpleGraph W} [DecidableRel J.Adj]
    {M : Finset (Sym2 V)} {r : V} {H : SimpleGraph (Option V)} [DecidableRel H.Adj]

omit [DecidableEq V] [DecidableEq W] in
theorem map_matching_on (f : V ↪ W) (hm : IsEdgeMatching G M)
    (he : ∀ a b, s(a,b) ∈ M → J.Adj (f a) (f b)) :
    IsEdgeMatching J (M.map f.sym2Map) := by
  constructor
  · intro e h
    obtain ⟨e,hem,rfl⟩ := mem_map.mp h
    obtain ⟨a,b⟩ := e
    exact J.mem_edgeFinset.mpr (he a b hem)
  · rintro e he e' he' hne v ⟨hv,hv'⟩
    obtain ⟨e,hem,rfl⟩ := mem_map.mp he
    obtain ⟨e',hem',rfl⟩ := mem_map.mp he'
    obtain ⟨w,hw,rfl⟩ := Sym2.mem_map.mp hv
    obtain ⟨w',hw',hww⟩ := Sym2.mem_map.mp hv'
    obtain rfl := f.injective hww
    exact hm.2 e hem e' hem' (fun h => hne (congrArg _ h)) w' ⟨hw,hw'⟩

/-- Sufficient local conditions on the edges of a split graph. -/
structure Splits (G : SimpleGraph V) (r : V) (H : SimpleGraph (Option V)) : Prop where
  internal : ∀ a b, a ≠ r → b ≠ r → G.Adj a b → H.Adj (some a) (some b)
  root : ∀ b, G.Adj r b → H.Adj (some r) (some b) ∨ H.Adj none (some b)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] [DecidableRel H.Adj] in
theorem Splits.connected (hs : Splits G r H) (hc : G.Connected)
    (ht : H.Reachable none (some r)) : H.Connected := by
  have step (a b : V) (h : G.Adj a b) : H.Reachable (some a) (some b) := by
    by_cases ha : a = r
    · subst a
      exact (hs.root _ h).elim Adj.reachable (fun e => ht.symm.trans e.reachable)
    by_cases hb : b = r
    · subst b
      exact ((hs.root _ h.symm).elim Adj.reachable (fun e => ht.symm.trans e.reachable)).symm
    exact (hs.internal _ _ ha hb h).reachable
  have walk {a b : V} (p : G.Walk a b) : H.Reachable (some a) (some b) := by
    induction p with
    | nil => exact .rfl
    | cons h _ ih => exact (step _ _ h).trans ih
  have all (v : Option V) : H.Reachable none v := by
    cases v with
    | none => exact .rfl
    | some v => exact ht.trans ((hc.preconnected r v).elim walk)
  exact { nonempty := ⟨none⟩, preconnected := fun a b => (all a).symm.trans (all b) }

/-- Only one edge of a matching can be incident to the root. Choosing
a copy of the root that retains this edge lifts the entire matching. -/
theorem Splits.lift_embedding (hs : Splits G r H) (hm : IsEdgeMatching G M) :
    ∃ f : V ↪ Option V, (∀ a, (f a).getD r = a) ∧ IsEdgeMatching H (M.map f.sym2Map) := by
  have choose_root : ∃ z : Option V, z.getD r = r ∧
      ∀ b, s(r,b) ∈ M → H.Adj z (some b) := by
    by_cases h : ∃ v, s(r,v) ∈ M
    · obtain ⟨v,hv⟩ := h
      have he (b : V) (hb : s(r,b) ∈ M) : v = b := edgeMatching_eq_of_mk_mem hm hv hb
      rcases hs.root v (G.mem_edgeFinset.mp (hm.1 hv)) with h | h
      · exact ⟨some r,rfl,fun b hb => he b hb ▸ h⟩
      · exact ⟨none,rfl,fun b hb => he b hb ▸ h⟩
    · exact ⟨some r,rfl,fun b hb => False.elim (h ⟨b,hb⟩)⟩
  obtain ⟨z,hz,hroot⟩ := choose_root
  let g (a : V) := if a = r then z else some a
  have hleft : Function.LeftInverse (fun v : Option V => v.getD r) g := by
    intro a
    by_cases h : a = r <;> simp [g,h,hz]
  let f : V ↪ Option V := ⟨g,hleft.injective⟩
  refine ⟨f,hleft,map_matching_on f hm ?_⟩
  intro a b hab
  have hadj : G.Adj a b := G.mem_edgeFinset.mp (hm.1 hab)
  change H.Adj (g a) (g b)
  by_cases ha : a = r
  · subst a
    simpa only [g,ite_eq_left (Eq.refl r),ite_eq_right hadj.ne'] using hroot b hab
  by_cases hb : b = r
  · subst b
    rw [Sym2.eq_swap] at hab
    simpa only [g,ite_eq_left (Eq.refl r),ite_eq_right ha] using (hroot a hab).symm
  simpa only [g,ite_eq_right ha,ite_eq_right hb] using hs.internal a b ha hb hadj

/-- Each vertex is missed by a matching with precisely two uncovered
vertices. We lift a matching missing its projection to the old graph. -/
theorem Splits.expose_two (hs : Splits G r H) (fc : IsFactorCritical G) (x : Option V) :
    ∃ N, IsEdgeMatching H N ∧ x ∉ matchedFinset N ∧
      2 * N.card + 2 = Fintype.card (Option V) := by
  obtain ⟨M,hm,hcov⟩ := ((factorCritical_iff G).mp fc).2 (x.getD r)
  obtain ⟨f,hf,hn⟩ := hs.lift_embedding hm
  refine ⟨_,hn,?_,?_⟩
  · rw [matched_map,hcov]
    intro hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    exact (mem_erase.mp hv).1 (hf v).symm
  · rw [card_map,← matchedFinset_card_eq_two_mul hm,hcov,Fintype.card_option]
    have h := card_erase_add_one (mem_univ (x.getD r))
    rw [card_univ] at h
    omega

/-- A connected split of a factor-critical graph has a perfect matching.
Since the split graph has even order, it has a nonexposable vertex by
Gallai–Edmonds. A matching missing that vertex and only one other vertex
is therefore strictly smaller than a maximum matching. -/
theorem Splits.perfect (hs : Splits G r H) (fc : IsFactorCritical G) (hc : H.Connected) :
    Matchable H univ := by
  have hnot : ¬ IsFactorCritical H := by
    intro h
    obtain ⟨_,_,_,hsize⟩ := hs.expose_two fc none
    obtain ⟨M,hm,hcov⟩ := ((factorCritical_iff H).mp h).2 none
    have hone := card_erase_add_one (mem_univ (none : Option V))
    rw [← hcov,matchedFinset_card_eq_two_mul hm,card_univ] at hone
    omega
  obtain ⟨x,hx⟩ := Gallai.exists_nonexposable H hc hnot
  obtain ⟨N,hn,hmiss,hsize⟩ := hs.expose_two fc x
  have hlt : N.card < maxMatchingSize H := lt_of_le_of_ne (matching_card_le_max H hn)
    (fun he => hx ((mem_gallaiD_iff H x).mpr ⟨N,⟨hn,he⟩,hmiss⟩))
  obtain ⟨P,hP⟩ := exists_isMaxEdgeMatching H
  refine ⟨P,hP.1,eq_of_subset_of_card_le (subset_univ _) ?_⟩
  rw [card_univ,matchedFinset_card_eq_two_mul hP.1,hP.2]
  omega

end MAP.Matching
