/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EndpointBackend
public import WeightTable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Appendix B. A maximum-weight paid exit

Use the projection of each vertex, including the fixed side of a
singleton, to test membership in the lifted cut. Among the paid rows
crossing this cut, take the first of maximum weight and return its two
projected names in order from outside to inside.
-/

@[expose] public section
namespace MAP.Backend.Saving

open MAP.Endpoint Cslib.Multigraph Turing.MultiTapeTM WCut

variable (I : Input) (A : List ℕ) (w : Weights) (ks : List ℕ)

def projectedName (x : ℕ) : ℕ :=
  let b := blockName I x
  if b ∈ A then 0 else sideName b (decide (x ≠ b))

def exitRows : Table :=
  I.2.2.filter fun r => decide
    ((projectedName I A r.2.1 ∈ ks ∧ projectedName I A r.2.2 ∉ ks) ∨
      (projectedName I A r.2.2 ∈ ks ∧ projectedName I A r.2.1 ∉ ks))

def heaviest (t : Table) : Row :=
  (t.filter fun r => t.all fun s => decide (¬ lookupW w r.1 < lookupW w s.1)).headD (0,0,0)

def heavyExit : ℕ × ℕ :=
  let r := heaviest w (exitRows I A ks)
  let u := projectedName I A r.2.1
  let v := projectedName I A r.2.2
  if u ∈ ks then (v,u) else (u,v)

@[fun_prop] theorem projectedName_polytime :
    ComputableInPolyTime (fun x : (Input × List ℕ) × ℕ => projectedName x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNames) encNat) encNat := by
  unfold projectedName
  fun_prop

@[fun_prop] theorem exitRows_polytime :
    ComputableInPolyTime (fun x : (Input × List ℕ) × List ℕ => exitRows x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNames) encNames) encTable := by
  unfold exitRows
  have hg := ComputableInPolyTime.fst (encProd encInput encNames) encNames
  have hp := ComputableInPolyTime.fst (encProd (encProd encInput encNames) encNames) encRow
  have hr := ComputableInPolyTime.snd (encProd (encProd encInput encNames) encNames) encRow
  have hu := ComputableInPolyTime.decide_mem hp.snd'
    (projectedName_polytime.comp (hp.fst'.prod hr.snd'.fst'))
  have hv := ComputableInPolyTime.decide_mem hp.snd'
    (projectedName_polytime.comp (hp.fst'.prod hr.snd'.snd'))
  apply ComputableInPolyTime.filterWithInput hg.fst'.snd'.snd'
  exact ComputableInPolyTime.decide_or
    (ComputableInPolyTime.decide_and hu (ComputableInPolyTime.decide_not hv))
    (ComputableInPolyTime.decide_and hv (ComputableInPolyTime.decide_not hu))

@[fun_prop] theorem heaviest_polytime :
    ComputableInPolyTime (fun x : Weights × Table => heaviest x.1 x.2)
      (encProd encWeights encTable) encRow := by
  let d := encProd encWeights encTable
  have hp := ComputableInPolyTime.fst d encRow
  have hr := ComputableInPolyTime.fst (encProd d encRow) encRow
  have hs := ComputableInPolyTime.snd (encProd d encRow) encRow
  have hw := hr.fst'.fst'
  have ht := ComputableInPolyTime.decide_not (ComputableInPolyTime.binary_lt'
    (lookupW_polytime.comp (hw.prod hr.snd'.fst')) (lookupW_polytime.comp (hw.prod hs.fst')))
  have hall := ComputableInPolyTime.allWith ht ComputableInPolyTime.id' hp.snd'
  have hf := ComputableInPolyTime.filterWith hall ComputableInPolyTime.id'
    (ComputableInPolyTime.snd encWeights encTable)
  exact (ComputableInPolyTime.headD (encA := encRow) (0,0,0)).comp hf

@[fun_prop] theorem heavyExit_polytime :
    ComputableInPolyTime (fun x : ((Input × List ℕ) × Weights) × List ℕ =>
        heavyExit x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd encInput encNames) encWeights) encNames)
      (encProd encNat encNat) := by
  have hp := ComputableInPolyTime.fst (encProd (encProd encInput encNames) encWeights) encNames
  have hk := ComputableInPolyTime.snd (encProd (encProd encInput encNames) encWeights) encNames
  have hr := heaviest_polytime.comp (hp.snd'.prod (exitRows_polytime.comp (hp.fst'.prod hk)))
  have hu := projectedName_polytime.comp (hp.fst'.prod hr.snd'.fst')
  have hv := projectedName_polytime.comp (hp.fst'.prod hr.snd'.snd')
  refine ((ComputableInPolyTime.decide_mem hk hu).ite (hv.prod hu) (hu.prod hv)).of_enc_eq ?_
  intro x
  simp only [Function.comp_apply,decide_eq_true_eq,heavyExit]

theorem heaviest_spec (t : Table) (ht : t ≠ []) :
    heaviest w t ∈ t ∧ ∀ s ∈ t, lookupW w s.1 ≤ lookupW w (heaviest w t).1 := by
  let L := t.filter fun r => t.all fun s => decide (¬ lookupW w r.1 < lookupW w s.1)
  have mem (r : Row) : r ∈ L ↔ r ∈ t ∧ ∀ s ∈ t, lookupW w s.1 ≤ lookupW w r.1 := by
    simp [L]
  apply (mem _).mp
  obtain ⟨r,hr,hm⟩ := Finset.exists_max_image t.toFinset (fun s => lookupW w s.1)
    (by simpa using ht)
  have hr' := (mem r).mpr ⟨List.mem_toFinset.mp hr,fun s hs => hm s (List.mem_toFinset.mpr hs)⟩
  change L.headD (0,0,0) ∈ L
  cases hl : L with
  | nil => exact False.elim (List.ne_nil_of_mem hr' hl)
  | cons _ _ => exact List.mem_cons_self

set_option synthInstance.maxSize 512

variable (h : Valid I) (hm : (network I h).FreeMatching)

theorem projectedName_spec (x : Vtx I) :
    projectedName I A x.val = pointName I A h
      (project (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) x) := by
  let b := (network I h).blockOf hm x
  have hb : blockName I x.val = (representative I h b).val := blockName_spec I h hm x
  have he : blockName I x.val ∈ A ↔ b ∈ decodeBlocks I A h := by rw [hb,mem_decodeBlocks]
  unfold projectedName
  dsimp only
  by_cases ha : b ∈ decodeBlocks I A h
  · rw [ite_eq_left (he.mpr ha),(project_none _ _ _ _).mpr ha]
    rfl
  · let i : Inactive (network I h) (decodeBlocks I A h) := ⟨b,ha⟩
    have hu : project (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) x =
        some (i,(rowOrientation I h hm).side x) := (project_some _ _ _ _).mpr ⟨rfl,rfl⟩
    rw [ite_eq_right (mt he.mp ha),hu,pointName]
    exact congrArg (fun c => sideName c (decide (x.val ≠ blockName I x.val))) hb

variable {K : Finset (EndpointPoint I A h)} (hn : ∀ p, pointName I A h p ∈ ks ↔ p ∈ K)

include hn in
theorem mem_exitRows (e : Entry I.2.2) :
    e.val ∈ exitRows I A ks ↔ e ∈ edgeCut (network I h).paid
      (Contraction.lift (project (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)) K) := by
  let a : Vtx I := ⟨e.val.2.1,(h.2.2 _ e.property).1⟩
  let b : Vtx I := ⟨e.val.2.2,(h.2.2 _ e.property).2.1⟩
  have he : (network I h).paid e = s(a,b) := rfl
  rw [exitRows,List.mem_filter,decide_eq_true_eq,and_iff_right e.property,
    projectedName_spec I A h hm a,projectedName_spec I A h hm b,hn,hn,
    EvenCuts.mem_cut_of_eq he,Contraction.mem_lift,Contraction.mem_lift]

include hn in
/-- The selected edge maximizes the supplied weight over the labelled cut.
Its first projected endpoint lies outside the shore and its second lies inside. -/
theorem heavyExit_spec
    (hnon : (edgeCut (network I h).paid
      (Contraction.lift (project (network I h) (decodeBlocks I A h) hm
        (rowOrientation I h hm)) K)).Nonempty) :
    let π := project (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
    let L := edgeCut (network I h).paid (Contraction.lift π K)
    ∃ e ∈ L, (∀ d ∈ L, lookupW w d.val.1 ≤ lookupW w e.val.1) ∧
      ∃ a b, (network I h).paid e = s(a,b) ∧ π a ∉ K ∧ π b ∈ K ∧
        heavyExit I A w ks = (pointName I A h (π a),pointName I A h (π b)) := by
  let π := project (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
  obtain ⟨f,hf⟩ := hnon
  have ht := List.ne_nil_of_mem ((mem_exitRows I A ks h hm hn f).mpr hf)
  obtain ⟨hr,hmax⟩ := heaviest_spec w (exitRows I A ks) ht
  let e : Entry I.2.2 := ⟨heaviest w (exitRows I A ks),(List.mem_filter.mp hr).1⟩
  have he := (mem_exitRows I A ks h hm hn e).mp hr
  refine ⟨e,he,fun d hd => hmax d.val ((mem_exitRows I A ks h hm hn d).mpr hd),?_⟩
  let a : Vtx I := ⟨e.val.2.1,(h.2.2 _ e.property).1⟩
  let b : Vtx I := ⟨e.val.2.2,(h.2.2 _ e.property).2.1⟩
  have hab : (network I h).paid e = s(a,b) := rfl
  rw [EvenCuts.mem_cut_of_eq hab,Contraction.mem_lift,Contraction.mem_lift] at he
  have hout : heavyExit I A w ks =
      if π a ∈ K then (pointName I A h (π b),pointName I A h (π a))
      else (pointName I A h (π a),pointName I A h (π b)) := by
    unfold heavyExit
    dsimp only
    rw [projectedName_spec I A h hm a,projectedName_spec I A h hm b]
    simp only [hn,π]
  rcases he with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · exact ⟨b,a,hab.trans Sym2.eq_swap,hb,ha,hout.trans (ite_eq_left ha)⟩
  · exact ⟨a,b,hab,ha,hb,hout.trans (ite_eq_right ha)⟩

end MAP.Backend.Saving
