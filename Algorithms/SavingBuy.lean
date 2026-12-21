/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EndpointBackend
public import MAP.CycleBuy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Appendix B. Buying the replacement matching

For each edge of the replacement matching, take the first paid row
whose endpoints admit the indicated points in either order. The test
includes a paid edge parallel to its own free pair. The two orientations
of a matching edge give the same list of eligible keys.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Endpoint MAP.Endpoint.Cycle
open Cslib.Combinatorics.HamiltonianAndGallai Turing.MultiTapeTM

variable (I : Input) (A : List ℕ)

/-- Eligible paid keys in input order, including those inside a single block. -/
def realizingKeys (u v : ℕ) : List ℕ :=
  (I.2.2.filter fun r => decide
    ((u ∈ attachments I A [] r.2.1 ∧ v ∈ attachments I A [] r.2.2) ∨
     (v ∈ attachments I A [] r.2.1 ∧ u ∈ attachments I A [] r.2.2))).map Prod.fst

variable (Z : List ℕ × List (ℕ × ℕ))

/-- The first side identifies each whole block in the alternating component. -/
def buyCycle : List ℕ × List ℕ :=
  ((inactiveNames I A).filter fun b => decide (sideName b false ∈ Z.1),
   (Z.2.filter fun a => decide
      (a.1 ∈ endpointNames I A ∧ a.2 ∈ endpointNames I A)).flatMap fun a =>
      (realizingKeys I A a.1 a.2).take 1)

@[fun_prop] theorem realizingKeys_polytime :
    ComputableInPolyTime (fun x : (Input × List ℕ) × ℕ × ℕ =>
        realizingKeys x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encInput encNames) (encProd encNat encNat)) encNames := by
  have hg := ComputableInPolyTime.fst (encProd encInput encNames) (encProd encNat encNat)
  have hp := ComputableInPolyTime.fst
    (encProd (encProd encInput encNames) (encProd encNat encNat)) encRow
  have he := ComputableInPolyTime.snd
    (encProd (encProd encInput encNames) (encProd encNat encNat)) encRow
  have hs := hp.fst'.prod (ComputableInPolyTime.const (encOut := encNames) [])
  have hx := attachments_polytime.comp (hs.prod he.snd'.fst')
  have hy := attachments_polytime.comp (hs.prod he.snd'.snd')
  unfold realizingKeys
  apply (ComputableInPolyTime.fst encNat (encProd encNat encNat)).map.comp
  apply ComputableInPolyTime.filterWithInput hg.fst'.snd'.snd'
  exact ComputableInPolyTime.decide_or
    (ComputableInPolyTime.decide_and (ComputableInPolyTime.decide_mem hx hp.snd'.fst')
      (ComputableInPolyTime.decide_mem hy hp.snd'.snd'))
    (ComputableInPolyTime.decide_and (ComputableInPolyTime.decide_mem hx hp.snd'.snd')
      (ComputableInPolyTime.decide_mem hy hp.snd'.fst'))

@[fun_prop] theorem buyCycle_polytime :
    ComputableInPolyTime (fun x : (Input × List ℕ) × List ℕ × List (ℕ × ℕ) =>
        buyCycle x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNames) (encProd encNames (encList (encProd encNat encNat))))
      (encProd encNames encNames) := by
  let e := encProd encNat encNat
  let z := encProd encNames (encList e)
  let d := encProd (encProd encInput encNames) z
  have hg := ComputableInPolyTime.fst (encProd encInput encNames) z
  have hs := ComputableInPolyTime.snd (encProd encInput encNames) z
  have hb := ComputableInPolyTime.snd d encNat
  have ht := sideName_polytime.comp (hb.prod (ComputableInPolyTime.const false))
  have hn := endpointNames_polytime.comp (hg.comp (ComputableInPolyTime.fst d e))
  have hp := ComputableInPolyTime.snd d e
  unfold buyCycle
  apply ComputableInPolyTime.prod
  · exact ComputableInPolyTime.filterWithInput (inactiveNames_polytime.comp hg)
      (ComputableInPolyTime.decide_mem ((ComputableInPolyTime.fst d encNat).snd'.fst') ht)
  · apply ComputableInPolyTime.flatMapWith
      (ComputableInPolyTime.listTakeWithInput realizingKeys_polytime
        (ComputableInPolyTime.const 1)) hg
    apply ComputableInPolyTime.filterWithInput hs.snd'
    exact ComputableInPolyTime.decide_and (ComputableInPolyTime.decide_mem hn hp.fst')
      (ComputableInPolyTime.decide_mem hn hp.snd')

theorem buyCycle_sub :
    (buyCycle I A Z).1 ⊆ (blockGraph I).vertices ∧ (buyCycle I A Z).2 ⊆ I.2.2.map Prod.fst := by
  constructor
  · intro b hb
    exact (List.mem_filter.mp (List.mem_filter.mp hb).1).1
  · intro k hk
    obtain ⟨a,_,hk⟩ := List.mem_flatMap.mp hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hk)
    exact List.mem_map.mpr ⟨r,(List.mem_filter.mp hr).1,rfl⟩

private theorem realizingKeys_swap (u v : ℕ) :
    realizingKeys I A u v = realizingKeys I A v u := by
  unfold realizingKeys
  congr 2
  funext r
  simp only [or_comm]

set_option synthInstance.maxSize 512

variable (h : Valid I) (hm : (network I h).FreeMatching)

private theorem realizes_iff (p q : EndpointPoint I A h) (e : Entry I.2.2) :
    Realizes (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) s(p,q) e ↔
      (pointName I A h p ∈ attachments I A [] e.val.2.1 ∧
       pointName I A h q ∈ attachments I A [] e.val.2.2) ∨
      (pointName I A h q ∈ attachments I A [] e.val.2.1 ∧
       pointName I A h p ∈ attachments I A [] e.val.2.2) := by
  let x : Vtx I := ⟨e.val.2.1,(h.2.2 _ e.property).1⟩
  let y : Vtx I := ⟨e.val.2.2,(h.2.2 _ e.property).2.1⟩
  have he : (network I h).paid e = s(x,y) := rfl
  have hs : selection I.2.1 [] = ∅ := by ext; simp
  rw [mem_attachments I A [] h hm x p,mem_attachments I A [] h hm y q,
    mem_attachments I A [] h hm x q,mem_attachments I A [] h hm y p,hs]
  constructor
  · rintro ⟨p',q',x',y',hpq,hxy,hx,hy⟩
    rcases Sym2.eq_iff.mp hpq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases Sym2.eq_iff.mp (he.symm.trans hxy) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨hx,hy⟩
    · exact .inr ⟨hy,hx⟩
    · exact .inr ⟨hx,hy⟩
    · exact .inl ⟨hy,hx⟩
  · rintro (⟨hx,hy⟩ | ⟨hx,hy⟩)
    · exact ⟨p,q,x,y,rfl,he,hx,hy⟩
    · exact ⟨q,p,x,y,Sym2.eq_swap,he,hx,hy⟩

private theorem mem_realizingKeys (p q : EndpointPoint I A h) (k : ℕ) :
    k ∈ realizingKeys I A (pointName I A h p) (pointName I A h q) ↔
      ∃ e : Entry I.2.2, e.val.1 = k ∧
        Realizes (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) s(p,q) e := by
  simp only [realizingKeys,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨r,⟨hr,ha⟩,he⟩
    exact ⟨⟨r,hr⟩,he,(realizes_iff I A h hm p q _).mpr ha⟩
  · rintro ⟨e,he,ha⟩
    exact ⟨e.val,⟨e.property,(realizes_iff I A h hm p q e).mp ha⟩,he⟩

private theorem first_realizing (a : Sym2 (EndpointPoint I A h))
    (ha : ∃ e, Realizes (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) a e) :
    ∃ e : Entry I.2.2,
      Realizes (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) a e ∧
      ∀ p q, a = s(p,q) →
        (realizingKeys I A (pointName I A h p) (pointName I A h q)).take 1 = [e.val.1] := by
  obtain ⟨p,q⟩ := a
  obtain ⟨e,he⟩ := ha
  have hm' := (mem_realizingKeys I A h hm p q e.val.1).mpr ⟨e,rfl,he⟩
  cases hs : realizingKeys I A (pointName I A h p) (pointName I A h q) with
  | nil => simp [hs] at hm'
  | cons k ks =>
    obtain ⟨d,rfl,hd⟩ := (mem_realizingKeys I A h hm p q k).mp (by rw [hs]; simp)
    refine ⟨d,hd,?_⟩
    intro u v huv
    rcases Sym2.eq_iff.mp huv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [hs]; rfl
    · rw [realizingKeys_swap,hs]; rfl

variable {T : Finset (EndpointPoint I A h)} {N : Finset (Sym2 (EndpointPoint I A h))}
    (hT : ∀ p, pointName I A h p ∈ Z.1 ↔ p ∈ T)
    (hN : ∀ p q, (pointName I A h p,pointName I A h q) ∈ Z.2 ∨
      (pointName I A h q,pointName I A h p) ∈ Z.2 ↔ s(p,q) ∈ N)

include hm hT in
private theorem purchased_blocks :
    decodeBlocks I (buyCycle I A Z).1 h = (blocks T).image Subtype.val := by
  ext b
  rw [mem_decodeBlocks]
  simp only [buyCycle,List.mem_filter,decide_eq_true_eq,mem_image]
  constructor
  · rintro ⟨hmem,ht⟩
    obtain ⟨i,he⟩ := (mem_inactiveNames I A h hm _).mp hmem
    have hb : i.val = b := representative_injective I h hm he
    subst b
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,(hT _).mp ht⟩,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(mem_inactiveNames I A h hm _).mpr ⟨i,rfl⟩,(hT _).mpr (mem_filter.mp hi).2⟩

include hm hN in
private theorem purchased_keys {sel : ↥N → Entry I.2.2}
    (hs : ∀ a : ↥N, ∀ p q, a.val = s(p,q) →
      (realizingKeys I A (pointName I A h p) (pointName I A h q)).take 1 = [(sel a).val.1]) :
    selection I.2.2 (buyCycle I A Z).2 = univ.image sel := by
  ext e
  rw [mem_selection]
  simp only [buyCycle,List.mem_flatMap,List.mem_filter,decide_eq_true_eq,mem_image]
  constructor
  · rintro ⟨⟨u,v⟩,⟨huv,hu,hv⟩,he⟩
    obtain ⟨p,rfl⟩ := (mem_endpointNames I A h hm u).mp hu
    obtain ⟨q,rfl⟩ := (mem_endpointNames I A h hm v).mp hv
    let a : ↥N := ⟨s(p,q),(hN p q).mp (.inl huv)⟩
    exact ⟨a,mem_univ _,key_injective h.2
      (List.mem_singleton.mp ((hs a p q rfl) ▸ he : e.val.1 ∈ [(sel a).val.1])).symm⟩
  · rintro ⟨⟨a,ha⟩,_,rfl⟩
    obtain ⟨p,q⟩ := a
    have hp := (mem_endpointNames I A h hm _).mpr ⟨p,rfl⟩
    have hq := (mem_endpointNames I A h hm _).mpr ⟨q,rfl⟩
    rcases (hN p q).mpr ha with hw | hw
    · exact ⟨_,⟨hw,hp,hq⟩,(hs ⟨_,ha⟩ p q rfl).symm ▸ List.mem_singleton_self _⟩
    · exact ⟨_,⟨hw,hq,hp⟩,(hs ⟨_,ha⟩ q p Sym2.eq_swap).symm ▸ List.mem_singleton_self _⟩

include hT hN in
/-- The scan purchases a protected cycle through the specified genuine pair
and the blocks incident to the prescribed paid label. -/
theorem buyCycle_spec
    {b w v : EndpointPoint I A h} {j : Entry I.2.1} {x y : Vtx I} {e : Entry I.2.2}
    (hb : b ∈ T) (hj : tag (network I h) (decodeBlocks I A h) b = some (.inl j))
    (hr : none ∉ T)
    (hclosed : ∀ p ∈ T, ∀ q, s(p,q) ∈ matching (network I h) (decodeBlocks I A h) → q ∈ T)
    (hn : IsEdgeMatching (graph (network I h) (decodeBlocks I A h) hm
      (rowOrientation I h hm) ∅) N) (hcov : matchedFinset N = T)
    (hedge : s(w,v) ∈ N) (hc : Joined T N)
    (he : (network I h).paid e = s(x,y))
    (hx : project (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) x = w)
    (hy : project (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) y = v) :
    let C := decodeBlocks I (buyCycle I A Z).1 h
    let P := selection I.2.2 (buyCycle I A Z).2
    Sum.inl j ∈ C ∧ Disjoint (decodeBlocks I A h) C ∧
      (network I h).blockOf hm x ∈ C ∧ (network I h).blockOf hm y ∈ C ∧
      (network I h).GoodOn hm C P ∅ ∧ P.card ≤ C.card := by
  choose sel hsel hs using fun a : ↥N => first_realizing I A h hm a.val
    (realizes_exists hn hcov hc hedge he hx hy a.property)
  dsimp only
  rw [purchased_blocks I A Z h hm hT,purchased_keys I A Z h hm hN hs]
  exact cycle_buy_of_realizes hb hj hr hclosed hn hcov hedge hc hx hy hsel

end MAP.Backend.Saving
