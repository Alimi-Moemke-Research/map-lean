/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CyclePairs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-!
# Appendix A. Continuing from an alternating cycle

Keep a specified block active throughout the ordinary purchase loop.
The first cycle already protects all its free edges, so no repairs
are needed after the last purchase.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Endpoint MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (I : Input)

def finishCycle (s : EarState) : List ℕ :=
  ((buyStep pickCycleEar (I,[]))^[(blockGraph I).vertices.length] (normalizeEar I s)).2

theorem cycle_sublist (t : EarState) (k : ℕ) :
    let s := (buyStep pickCycleEar (I,[]))^[k] (normalizeEar I t)
    s.1.Sublist (blockGraph I).vertices ∧ s.2.Sublist (I.2.2.map Prod.fst) := by
  cases k with
  | zero => exact normalizeEar_sublist I _
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact normalizeEar_sublist I _

theorem finishCycle_polytime :
    ComputableInPolyTime (fun x : Input × EarState => finishCycle x.1 x.2)
      (encProd encInput encEarState) encNames := by
  let enc := encProd encInput encEarState
  have hp : ComputableInPolyTime (fun x : Input × EarState => (x.1,([] : List ℕ)))
      enc (encProd encInput encNames) := by unfold enc; fun_prop
  have hv : ComputableInPolyTime (fun x : Input × EarState => (blockGraph x.1).vertices)
      enc encNames := by unfold enc; fun_prop
  have he : ComputableInPolyTime (fun x : Input × EarState => x.1.2.2.map Prod.fst)
      enc encNames := by unfold enc; fun_prop
  have hi : ComputableInPolyTime (fun x : Input × EarState => normalizeEar x.1 x.2)
      enc encEarState := normalizeEar_polytime
  have hn := (ComputableInPolyTime.length encNat (encL := encNames)).comp hv
  have bound := (hv.prod he).polyBounded_length
  refine (ComputableInPolyTime.iterateWith (step := buyStep pickCycleEar)
    hp hn hi (buyStep_polytime pickCycleEar pickCycleEar_polytime) bound ?_).snd'
  intro x k _
  obtain ⟨hl,hr⟩ := cycle_sublist x.1 x.2 k
  simp only [encEarState,length_encProd]
  have h1 := length_encList_sublist encNat hl
  have h2 := length_encList_sublist encNat hr
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) 1) h2

set_option synthInstance.maxSize 512

variable (h : Valid I) (hi : (network I h).IsInstance)
    (r : (network I h).Block)
    (hK : IsFactorCritical (Twins.graph ((network I h).blockGraph hi.2.1) r 1))

include hK in
theorem cycleStep_progress (B : Finset (Entry I.2.1))
    (hf : selection I.2.1 [] ⊆ B) (s : EarState)
    (ha : r ∈ decodeBlocks I s.1 h)
    (hc : IsFactorCritical (graph (network I h) (decodeBlocks I s.1 h) hi.2.1
      (rowOrientation I h hi.2.1) (selection I.2.1 [])))
    (hp : (network I h).GoodOn hi.2.1 (decodeBlocks I s.1 h) (selection I.2.2 s.2) B) :
    let U := decodeBlocks I s.1 h
    let s' := buyStep pickCycleEar (I,[]) s
    let U' := decodeBlocks I s'.1 h
    U ⊆ U' ∧ (U = univ ∨ U.card < U'.card) ∧
      (network I h).GoodOn hi.2.1 U' (selection I.2.2 s'.2) B ∧
      (selection I.2.2 s'.2).card + doubleCost I h hi.2.1 r U' ≤
        (selection I.2.2 s.2).card + doubleCost I h hi.2.1 r U := by
  dsimp only [buyStep]
  rw [normalize_blocks I h hi,normalize_purchases]
  by_cases hu : decodeBlocks I s.1 h = univ
  · rw [ite_eq_left ((doneEar_iff I h hi s.1).mpr hu)]
    exact ⟨Subset.rfl,.inl hu,hp,le_rfl⟩
  rw [ite_eq_right (mt (doneEar_iff I h hi s.1).mp hu)]
  dsimp only
  obtain ⟨L,es,hb,hr,hn,hL,he,drop⟩ := pickCycleEar_spec I s.1 [] h hi ⟨r,ha⟩ hu hc r ha hK
  rw [decodeBlocks_append,selection_append,hL,he]
  rw [hL] at drop
  obtain ⟨cost,gain⟩ := hr.card_extension hb (selection I.2.2 s.2)
  have hl := List.length_pos_of_ne_nil hr.nonempty
  exact ⟨subset_union_left,.inr (by omega),Network.goodOn_realized hp hf hr hn hb,by omega⟩

include hK in
theorem cycleRun (B : Finset (Entry I.2.1))
    (hf : selection I.2.1 [] ⊆ B) (k : ℕ) (s : EarState)
    (hk : Fintype.card (network I h).Block ≤ (decodeBlocks I s.1 h).card + k)
    (ha : r ∈ decodeBlocks I s.1 h)
    (hc : IsFactorCritical (graph (network I h) (decodeBlocks I s.1 h) hi.2.1
      (rowOrientation I h hi.2.1) (selection I.2.1 [])))
    (hp : (network I h).GoodOn hi.2.1 (decodeBlocks I s.1 h) (selection I.2.2 s.2) B) :
    let q := selection I.2.2 (((buyStep pickCycleEar (I,[]))^[k] s).2)
    (network I h).Protected q B ∧ q.card ≤ (selection I.2.2 s.2).card +
      doubleCost I h hi.2.1 r (decodeBlocks I s.1 h) := by
  induction k generalizing s with
  | zero =>
    have hu := eq_univ_of_card (decodeBlocks I s.1 h)
      (le_antisymm (card_le_univ _) (by simpa using hk))
    rw [hu] at hp
    exact ⟨Network.protected_of_goodOn hp,Nat.le_add_right _ _⟩
  | succ k ih =>
    obtain ⟨hsub,hgain,hp',hcost⟩ := cycleStep_progress I h hi r hK B hf s ha hc hp
    let s' := buyStep pickCycleEar (I,[]) s
    have hk' : Fintype.card (network I h).Block ≤ (decodeBlocks I s'.1 h).card + k := by
      rcases hgain with hdone | hlt
      · have hu : decodeBlocks I s'.1 h = univ :=
          eq_univ_of_forall (fun v => hsub (hdone.symm ▸ mem_univ v))
        rw [hu,card_univ]
        exact Nat.le_add_right _ _
      · unfold s'
        omega
    have hc' := factorCritical_mono (network I h) _ _ hi.2.1 _ _ hsub hc
    obtain ⟨hq,hb⟩ := ih s' hk' (hsub ha) hc' hp'
    rw [Function.iterate_succ_apply]
    exact ⟨hq,hb.trans hcost⟩

include hK in
theorem finishCycle_spec (s : EarState) {b : (network I h).Block}
    {M : Finset (Sym2 (network I h).Block)}
    (hm : IsEdgeMatching ((network I h).blockGraph hi.2.1) M)
    (hcov : matchedFinset M = univ) (he : s(r,b) ∈ M)
    (hr : r ∈ decodeBlocks I s.1 h) (hb : b ∈ decodeBlocks I s.1 h)
    (hc : IsFactorCritical (graph (network I h) (decodeBlocks I s.1 h) hi.2.1
      (rowOrientation I h hi.2.1) ∅))
    (hp : (network I h).GoodOn hi.2.1 (decodeBlocks I s.1 h) (selection I.2.2 s.2) ∅)
    (hs : (selection I.2.2 s.2).card = (decodeBlocks I s.1 h).card) :
    let Q := selection I.2.2 (finishCycle I s)
    (network I h).Feasible Q ∧ 2 * Q.card + 2 ≤ 3 * Fintype.card (network I h).Block := by
  have hn := normalize_blocks I h hi s
  have hz : selection I.2.1 [] = ∅ := by ext; simp
  have hk : Fintype.card (network I h).Block ≤
      (decodeBlocks I (normalizeEar I s).1 h).card + (blockGraph I).vertices.length := by
    rw [← Fintype.card_congr (blockEquiv I h hi.2.1),Cslib.Complexity.Graph.card_vertexSubtype]
    exact (List.toFinset_card_le _).trans (Nat.le_add_left _ _)
  obtain ⟨hq,hcost⟩ := cycleRun I h hi r hK ∅ hz.subset _ (normalizeEar I s) hk
    (by rwa [hn]) (by rwa [hn,hz]) (by rwa [hn,normalize_purchases])
  rw [hn,normalize_purchases,hs] at hcost
  refine ⟨fun S hS => by simpa [finishCycle] using hq S hS,?_⟩
  have hpay := Twins.first_payment hm hcov he hr hb
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcost) 2) hpay

end MAP.Backend
