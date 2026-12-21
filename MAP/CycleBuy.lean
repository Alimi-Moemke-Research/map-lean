/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleBuyCuts

/-!
# Purchasing the alternating cycle in a confined component

Each inactive block on the cycle costs one paid edge. The two
matchings cover the same set of points, so they cross every shore
with equal parity. A cut with at most one crossing label therefore
cannot separate two vertices of the purchased blocks.
-/

@[expose] public section
namespace MAP.Endpoint

open Finset MAP.EvenCuts Cslib.Multigraph Cslib.Combinatorics.HamiltonianAndGallai Cycle

variable {V F E : Type} [Fintype V] [DecidableEq V]

private theorem zero_sides {L : Type} [Fintype L] [DecidableEq L]
    {ends : L → Sym2 V} {D : Finset L} {T : Finset V} {d : L} {u v : V}
    (hc : (edgeCut ends T ∩ D).card = 0) (hd : d ∈ D)
    (he : ends d = s(u,v)) : u ∈ T ↔ v ∈ T := by
  have hn : d ∉ edgeCut ends T := fun h =>
    notMem_empty d ((card_eq_zero.mp hc) ▸ mem_inter.mpr ⟨h,hd⟩)
  rw [mem_cut_of_eq he] at hn
  exact ⟨fun hu => Classical.byContradiction fun hv => hn (.inl ⟨hu,hv⟩),
    fun hv => Classical.byContradiction fun hu => hn (.inr ⟨hv,hu⟩)⟩

variable [Fintype F] [Fintype E] [DecidableEq F] [DecidableEq E]
    {G : Network V F E} {A : Finset G.Block} {hm : G.FreeMatching} {o : Orientation G}
    {T : Finset (Point G A)} {N : Finset (Sym2 (Point G A))}
    {b w v : Point G A} {j : F} {x y : V} {e : E}
    (hr : none ∉ T) (hclosed : ∀ p ∈ T, ∀ q, s(p,q) ∈ matching G A → q ∈ T)
    (hn : IsEdgeMatching (graph G A hm o ∅) N) (hcov : matchedFinset N = T)
    (hc : Joined T N)

include hr hclosed hn hcov hc in
private theorem cycle_good {sel : ↥N → E}
    (hsel : ∀ a, Realizes G A hm o a.val (sel a)) (hi : Function.Injective sel) :
    G.GoodOn hm ((blocks T).image Subtype.val) (univ.image sel) ∅ := by
  intro X hcut _ u z hu hz
  let S := side G A hm o X
  have hf := (free_cover hr hclosed).count pair_loopless S
  have hp := (new_cover hn hcov).count (new_loopless hn) S
  have hle := pairs_le hclosed hcov hsel X
  have hle' := labels_le hr hcov hsel hi X
  change (edgeCut pair S ∩ blocks T).card ≤ _ at hle
  change (edgeCut (fun a : ↥N => a.val) S ∩ univ).card ≤ _ at hle'
  have h0 : (edgeCut pair S ∩ blocks T).card = 0 := by omega
  have h1 : (edgeCut (fun a : ↥N => a.val) S ∩ univ).card = 0 := by omega
  have step (p : Point G A) (ha : p ∈ T) (q : Point G A)
      (h : s(p,q) ∈ matching G A ∨ s(p,q) ∈ N) : p ∈ S ↔ q ∈ S := by
    rcases h with h | h
    · obtain ⟨i,_,he⟩ := mem_image.mp h
      change pair i = s(p,q) at he
      apply zero_sides h0 _ he
      rcases Sym2.eq_iff.mp he with ⟨h₁,_⟩ | ⟨_,h₁⟩
      · exact (mem_blocks hclosed i false).mpr (h₁.symm ▸ ha)
      · exact (mem_blocks hclosed i true).mpr (h₁.symm ▸ ha)
    · exact zero_sides h1 (mem_univ (⟨s(p,q),h⟩ : ↥N)) rfl
  have hpu := (block_project (o := o) hr hclosed).mp hu
  have hpz := (block_project (o := o) hr hclosed).mp hz
  have h := hc (fun p => p ∈ S) step _ hpu _ hpz
  have he (a : V) (ha : project G A hm o a ∈ T) : project G A hm o a ∈ S ↔ a ∈ X :=
    mem_side (fun hn => hr (hn ▸ ha)) ⟨rfl,.inl rfl⟩
  exact (he u hpu).symm.trans (h.trans (he z hpz))

/-- Any choice of a realizing label per matching edge yields a protected
set of blocks at a cost of at most one label per block. -/
theorem cycle_buy_of_realizes (hb : b ∈ T) (hj : tag G A b = some (.inl j))
    (hr : none ∉ T) (hclosed : ∀ p ∈ T, ∀ q, s(p,q) ∈ matching G A → q ∈ T)
    (hn : IsEdgeMatching (graph G A hm o ∅) N) (hcov : matchedFinset N = T)
    (hedge : s(w,v) ∈ N) (hc : Joined T N)
    (hx : project G A hm o x = w) (hy : project G A hm o y = v)
    {sel : ↥N → E} (hsel : ∀ a, Realizes G A hm o a.val (sel a)) :
    let C := (blocks T).image Subtype.val
    let P := univ.image sel
    Sum.inl j ∈ C ∧ Disjoint A C ∧ G.blockOf hm x ∈ C ∧ G.blockOf hm y ∈ C ∧
      G.GoodOn hm C P ∅ ∧ P.card ≤ C.card := by
  have hi : Function.Injective sel := by
    intro a d had
    exact Subtype.ext (realizes_unique hn hcov hc hb hj a.property d.property
      (hsel a) (had.symm ▸ hsel d))
  refine ⟨block_tag hr hclosed hb hj,
    ?_,?_,?_,cycle_good hr hclosed hn hcov hc hsel hi,?_⟩
  · apply disjoint_left.mpr
    intro a ha h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact i.property ha
  · rw [block_project (o := o) hr hclosed,hx]
    exact in_cycle hcov hedge (Sym2.mem_mk_left ..)
  · rw [block_project (o := o) hr hclosed,hy]
    exact in_cycle hcov hedge (Sym2.mem_mk_right ..)
  · rw [card_image_of_injective _ hi,card_image_of_injective _ Subtype.val_injective]
    have hf := (free_cover hr hclosed).card pair_loopless
    have hp := (new_cover hn hcov).card (new_loopless hn)
    omega

/-- The selected cycle contains the specified genuine pair and both ends of
the prescribed paid edge. Its protection requires no designated labels. -/
theorem cycle_buy (hb : b ∈ T) (hj : tag G A b = some (.inl j))
    (hr : none ∉ T) (hclosed : ∀ p ∈ T, ∀ q, s(p,q) ∈ matching G A → q ∈ T)
    (hn : IsEdgeMatching (graph G A hm o ∅) N) (hcov : matchedFinset N = T)
    (hedge : s(w,v) ∈ N) (hc : Joined T N)
    (he : G.paid e = s(x,y)) (hx : project G A hm o x = w)
    (hy : project G A hm o y = v) :
    ∃ C : Finset G.Block, ∃ P : Finset E, Sum.inl j ∈ C ∧ Disjoint A C ∧
      G.blockOf hm x ∈ C ∧ G.blockOf hm y ∈ C ∧ G.GoodOn hm C P ∅ ∧ P.card ≤ C.card := by
  choose sel hsel using fun a : ↥N => realizes_exists hn hcov hc hedge he hx hy a.property
  exact ⟨_,_,cycle_buy_of_realizes hb hj hr hclosed hn hcov hedge hc hx hy hsel⟩

end MAP.Endpoint
