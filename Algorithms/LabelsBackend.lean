/- SPDX-License-Identifier: Apache-2.0 -/
module

public import TraceBackend
public import MAP.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Recovering paid keys from the computed endpoint path

Scan consecutive positions of the path. Inside each matching pair
both points have the same tag, so no paid row is available. Between
two successive pairs take the first available paid row in input order.
The first and last contacts retain their prescribed keys.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Endpoint MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (I : Input) (A S : List ℕ)

/-- Every key realizing an adjacency, in the order of the paid table. -/
def linkKeys (p q : ℕ) : List ℕ :=
  (I.2.2.filter fun r => decide
    ((p,q) ∈ linkPairs I A S r ∨ (q,p) ∈ linkPairs I A S r)).map Prod.fst

/-- At most one key from each consecutive pair of path positions. -/
def internalKeys (P : List ℕ) : List ℕ :=
  (P.zip (P.drop 1)).flatMap fun t => (linkKeys I A S t.1 t.2).take 1

/-- Prescribe the two root contacts and compute the internal links. -/
def earKeys (e f : ℕ) : List ℕ :=
  e :: (internalKeys I A S (contactPath I A S e f) ++ [f])

section Time

@[fun_prop] theorem linkKeys_polytime :
    ComputableInPolyTime (fun x : SplitInput => linkKeys x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)
      encSplitInput encNames := by
  have ht : ComputableInPolyTime (fun x : SplitInput => x.1.1.1.2.2)
      encSplitInput encTable := by fun_prop
  have hp := ComputableInPolyTime.fst encSplitInput encRow
  have hr := ComputableInPolyTime.snd encSplitInput encRow
  have hl := linkPairs_polytime.comp (hp.fst'.prod hr)
  have he : ComputableInPolyTime (fun x : SplitInput × Row => decide
      ((x.1.2.1,x.1.2.2) ∈ linkPairs x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.2 ∨
      (x.1.2.2,x.1.2.1) ∈ linkPairs x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.2))
      (encProd encSplitInput encRow) encBool := by fun_prop
  exact (ComputableInPolyTime.map (ComputableInPolyTime.fst encNat (encProd encNat encNat))).comp
    (ComputableInPolyTime.filterWithInput ht he)

@[fun_prop] theorem internalKeys_polytime :
    ComputableInPolyTime (fun x : EndpointInput × List ℕ =>
      internalKeys x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encEndpointInput encNames) encNames := by
  have hp := ComputableInPolyTime.fst encEndpointInput encNames
  have hs := ComputableInPolyTime.snd encEndpointInput encNames
  have hz := (ComputableInPolyTime.zip encNat encNat).comp
    (hs.prod (ComputableInPolyTime.listDropWithInput hs (ComputableInPolyTime.const 1)))
  exact ComputableInPolyTime.flatMapWith
    (ComputableInPolyTime.listTakeWithInput linkKeys_polytime (ComputableInPolyTime.const 1)) hp hz

@[fun_prop] theorem earKeys_polytime :
    ComputableInPolyTime (fun x : SplitInput => earKeys x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)
      encSplitInput encNames := by
  have hp := ComputableInPolyTime.fst encEndpointInput (encProd encNat encNat)
  have he := ComputableInPolyTime.snd encEndpointInput (encProd encNat encNat)
  have hi := internalKeys_polytime.comp (hp.prod contactPath_polytime)
  have hf := ComputableInPolyTime.cons' he.snd' (ComputableInPolyTime.const (encOut := encNames) [])
  exact ComputableInPolyTime.cons' he.fst' ((ComputableInPolyTime.listAppend encNat).comp
    (hi.prod hf))

end Time

theorem internalKeys_cons (x y : ℕ) (xs : List ℕ) :
    internalKeys I A S (x :: y :: xs) =
      (linkKeys I A S x y).take 1 ++ internalKeys I A S (y :: xs) := by
  simp only [internalKeys,List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,List.flatMap_cons]

set_option synthInstance.maxSize 512

variable (h : Valid I) (hm : (network I h).FreeMatching)

/-- Lookup agrees with the mathematical link predicate, including both
recorded orientations of a paid edge. -/
theorem mem_linkKeys (p q : EndpointPoint I A h) {k : ℕ} :
    k ∈ linkKeys I A S (pointName I A h p) (pointName I A h q) ↔
      ∃ e : Entry I.2.2, e.val.1 = k ∧ Link (network I h) (decodeBlocks I A h) hm
        (rowOrientation I h hm) (selection I.2.1 S) p q e := by
  rw [linkKeys,List.mem_map]
  constructor
  · rintro ⟨r,hr,hk⟩
    obtain ⟨hr,he⟩ := List.mem_filter.mp hr
    exact ⟨⟨r,hr⟩,hk,(linkPairs_spec I A S h hm _ p q).mp (of_decide_eq_true he)⟩
  · rintro ⟨e,hk,hl⟩
    exact ⟨e.val,List.mem_filter.mpr ⟨e.property,decide_eq_true
      ((linkPairs_spec I A S h hm e p q).mpr hl)⟩,hk⟩

include hm in
private theorem linkKeys_pair (x : Inactive (network I h) (decodeBlocks I A h) × Bool) :
    linkKeys I A S (pointName I A h (some x)) (pointName I A h (some (x.1,!x.2))) = [] := by
  by_contra hn
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨_,_,hl⟩ := (mem_linkKeys I A S h hm _ _).mp hk
  exact hl.1 rfl

private theorem first_linkKey (p q : EndpointPoint I A h)
    (hex : ∃ e, Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
      (selection I.2.1 S) p q e) :
    ∃ e : Entry I.2.2, Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
      (selection I.2.1 S) p q e ∧
      (linkKeys I A S (pointName I A h p) (pointName I A h q)).take 1 = [e.val.1] := by
  obtain ⟨e,he⟩ := hex
  have hk := (mem_linkKeys I A S h hm p q).mpr ⟨e,rfl,he⟩
  cases hL : linkKeys I A S (pointName I A h p) (pointName I A h q) with
  | nil => simp [hL] at hk
  | cons k ks =>
    obtain ⟨d,rfl,hd⟩ := (mem_linkKeys I A S h hm p q (k := k)).mp (by rw [hL]; simp)
    exact ⟨d,hd,rfl⟩

/-- On a suffix, the only selected label that can meet the root is the
prescribed final contact. All others meet only blocks in this suffix. -/
private theorem internalKeys_suffix
    {x : Inactive (network I h) (decodeBlocks I A h) × Bool}
    {L : List (Inactive (network I h) (decodeBlocks I A h) × Bool)}
    {f : Entry I.2.2}
    (hn : ((x :: L).map Prod.fst).Nodup)
    (hc : (x :: L).IsChain (Follows (network I h) (decodeBlocks I A h) hm
      (rowOrientation I h hm) (selection I.2.1 S)))
    (hf : Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
      (selection I.2.1 S) (some (((x :: L).getLast (by simp)).1,
        !((x :: L).getLast (by simp)).2)) none f) :
    ∃ es : List (Entry I.2.2),
      Realized (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S) (some (x.1,!x.2)) L (es ++ [f]) ∧ (es ++ [f]).Nodup ∧
      internalKeys I A S ((pairPath (network I h) (decodeBlocks I A h) (x :: L)).map
        (pointName I A h)) = es.map (fun d => d.val.1) ∧
      ∀ e ∈ es ++ [f], ∀ r s, Link (network I h) (decodeBlocks I A h) hm
        (rowOrientation I h hm) (selection I.2.1 S) r s e →
        (tag (network I h) (decodeBlocks I A h) r = none ∧ e = f) ∨
          ∃ b ∈ (x :: L).map Prod.fst, tag (network I h) (decodeBlocks I A h) r = some b.val := by
  induction L generalizing x with
  | nil =>
    refine ⟨[],.last hf,by simp,?_,?_⟩
    · rw [pairPath,List.map_cons,List.map_cons,internalKeys_cons,linkKeys_pair I A S h hm]
      rfl
    intro e he r s hlink
    obtain rfl := List.mem_singleton.mp he
    rcases hlink.tag_cases hf with h' | h'
    · exact Or.inr ⟨x.1,by simp,h'⟩
    · exact Or.inl ⟨h',rfl⟩
  | cons y ys ih =>
    obtain ⟨hxy,htail⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨hx,hny⟩ := List.nodup_cons.mp (show
      (x.1 :: (y :: ys).map Prod.fst).Nodup from hn)
    have hne : x.1 ≠ y.1 := by
      intro he
      apply hx
      rw [he]
      exact List.mem_cons_self
    have hex := hxy.2.resolve_left (fun he => hne (Subtype.ext (Option.some.inj he)))
    obtain ⟨e,he,hkey⟩ := first_linkKey I A S h hm _ _ hex
    obtain ⟨es,hreal,hnd,hkeys,hcases⟩ := ih hny htail hf
    refine ⟨e :: es,.step he hreal,List.nodup_cons.mpr ⟨?_,hnd⟩,?_,?_⟩
    · intro hmem
      rcases hcases e hmem _ _ he with h' | ⟨b,hb,hb'⟩
      · cases h'.1
      · exact hx ((Subtype.ext (Option.some.inj hb') : x.1 = b).symm ▸ hb)
    · rw [pairPath,List.map_cons,List.map_cons,internalKeys_cons,linkKeys_pair I A S h hm]
      rw [pairPath,List.map_cons] at hkeys ⊢
      rw [internalKeys_cons,hkey,hkeys]
      rfl
    · intro d hd r s hlink
      rcases List.mem_cons.mp hd with rfl | hmem
      · rcases hlink.tag_cases he with h' | h'
        · exact Or.inr ⟨x.1,by simp,h'⟩
        · exact Or.inr ⟨y.1,by simp,h'⟩
      · rcases hcases d hmem r s hlink with h' | ⟨b,hb,hb'⟩
        · exact Or.inl h'
        · exact Or.inr ⟨b,List.mem_cons_of_mem _ hb,hb'⟩

variable (e f : Entry I.2.2)

/-- The computed internal keys realize the specified alternating path,
with no repeated paid label. -/
theorem internalKeys_spec {P : List (EndpointPoint I A h)}
    {N : Finset (Sym2 (EndpointPoint I A h))}
    (hp : AlternatingPairs (matching (network I h) (decodeBlocks I A h)) N none P)
    (hN : IsEdgeMatching (graph (network I h) (decodeBlocks I A h) hm
      (rowOrientation I h hm) (selection I.2.1 S)) N)
    (hn : P.Nodup) (hne : P ≠ [])
    (he : Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
      (selection I.2.1 S) none (P.head hne) e)
    (hf : Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
      (selection I.2.1 S) (P.getLast hne) none f) (hef : e ≠ f) :
    ∃ (L : List (Inactive (network I h) (decodeBlocks I A h) × Bool))
      (es : List (Entry I.2.2)), P = pairPath (network I h) (decodeBlocks I A h) L ∧
      L ≠ [] ∧ (L.map Prod.fst).Nodup ∧
      Realized (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S) none L (e :: (es ++ [f])) ∧ (e :: (es ++ [f])).Nodup ∧
      internalKeys I A S (P.map (pointName I A h)) = es.map (fun d => d.val.1) := by
  have hc := (hp.chain (matching_ok _ _ _ _ _) hN).left_of_append
  obtain ⟨L,rfl⟩ := expand_pairs hp
  cases L with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
    rw [pairPath_last x] at hf
    have hn' := pairPath_nodup hn
    obtain ⟨es,hreal,hnd,hkeys,hcases⟩ :=
      internalKeys_suffix I A S h hm hn' (pairPath_chain hc) hf
    refine ⟨_,es,rfl,List.cons_ne_nil _ _,hn',.step he hreal,List.nodup_cons.mpr ⟨?_,hnd⟩,hkeys⟩
    intro hmem
    rcases hcases e hmem _ _ he with h' | ⟨_,_,h'⟩
    · exact hef h'.2
    · cases h'

/-- The selected list, including its contacts, realizes the same
visited blocks as the successful split-graph trace. -/
theorem earKeys_spec (ht : pairTest I A S e.val.1 f.val.1 = true) :
    ∃ (L : List (Inactive (network I h) (decodeBlocks I A h) × Bool))
      (es : List (Entry I.2.2)),
      contactPath I A S e.val.1 f.val.1 =
        (pairPath (network I h) (decodeBlocks I A h) L).map (pointName I A h) ∧
      L ≠ [] ∧ (L.map Prod.fst).Nodup ∧
      Realized (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S) none L (e :: (es ++ [f])) ∧ (e :: (es ++ [f])).Nodup ∧
      earKeys I A S e.val.1 f.val.1 = (e :: (es ++ [f])).map (fun d => d.val.1) := by
  obtain ⟨x,l,N,hnd,_,hn,hpath,hx,hz,he⟩ := contactPath_spec I A S h hm e f ht
  obtain ⟨L,es,hl,hne,hb,hr,hd,hkeys⟩ :=
    internalKeys_spec I A S h hm e f hpath hn hnd (List.cons_ne_nil _ _) hx hz
      (pairTest_distinct I A S e f ht)
  refine ⟨L,es,he.trans (congrArg (List.map (pointName I A h)) hl),hne,hb,hr,hd,?_⟩
  rw [earKeys,he,hkeys,List.map_cons,List.map_append]
  rfl

include hm in
theorem earKeys_nodup (ht : pairTest I A S e.val.1 f.val.1 = true) :
    (earKeys I A S e.val.1 f.val.1).Nodup := by
  obtain ⟨L,es,_,_,_,_,hd,hkeys⟩ := earKeys_spec I A S h hm e f ht
  rw [hkeys]
  exact hd.map (key_injective h.2)

end MAP.Backend
