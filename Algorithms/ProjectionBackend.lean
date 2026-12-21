/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JoinBackend
public import MateBackend
public import LocalGraph
public import ContractionBackend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Lifting a computed expansion by one matching query

Expose one occurrence of the contracted vertex in the quotient expansion.
Every other occurrence is assigned the first possible attachment to its
mate, or the contraction representative if both ends are marked. Positions
with a different name keep it. The resulting list represents the lift.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Backend.Separator MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (G : Cslib.Complexity.Graph) (X ys : List ℕ) (b : ℕ)

def rootIndex : ℕ :=
  rowName ((List.range ys.length).filter fun i => decide (nameAt ys i = b))

def attachment (a : ℕ) : ℕ :=
  if a = b then b else rowName (X.filter (G.adjBool a))

def renameAt (r i : ℕ) : ℕ :=
  if nameAt ys i = b then
    let j := mate (twinGraph (contract G X b) ys) r i
    attachment G X b (nameAt ys j)
  else nameAt ys i

def mergeNames (xs : List ℕ) : List ℕ :=
  let r := rootIndex ys b
  joinNames xs ys r (renameAt G X ys b r)

private theorem first_member {L : List ℕ} (h : ∃ i, i ∈ L) : rowName L ∈ L := by
  cases L with
  | nil => simp at h
  | cons => exact List.mem_cons_self

theorem nameAt_mem {i : ℕ} (hi : i < ys.length) : nameAt ys i ∈ ys := by
  rw [nameAt,List.getElem?_eq_getElem hi]
  exact List.getElem_mem _

theorem rootIndex_spec (hb : b ∈ ys) :
    rootIndex ys b < ys.length ∧ nameAt ys (rootIndex ys b) = b := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hb
  have he' : nameAt ys i = b := by simp [nameAt,hi,he]
  have h := first_member (L := (List.range ys.length).filter fun j => decide (nameAt ys j = b))
    ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true he'⟩⟩
  exact ⟨List.mem_range.mp (List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2⟩

theorem attachment_spec (hb : b ∈ X) {a : ℕ}
    (hex : a ≠ b → ∃ v ∈ X, G.toSimpleGraph.Adj v a) :
    attachment G X b a ∈ X ∧ ((a = b ∧ attachment G X b a = b) ∨
      (a ≠ b ∧ G.toSimpleGraph.Adj (attachment G X b a) a)) := by
  by_cases ha : a = b
  · simp [attachment,ha,hb]
  obtain ⟨v,hv,he⟩ := hex ha
  have hx := first_member (L := X.filter (G.adjBool a))
    ⟨v,List.mem_filter.mpr ⟨hv,by rw [Cslib.Complexity.Graph.adjBool_eq_true_iff]; exact he.symm⟩⟩
  rw [attachment,ite_eq_right ha]
  exact ⟨(List.mem_filter.mp hx).1,.inr ⟨ha,
    by apply SimpleGraph.Adj.symm; rw [← Cslib.Complexity.Graph.adjBool_eq_true_iff]; exact (List.mem_filter.mp hx).2⟩⟩

theorem projected_edge (hy : ys ⊆ (contract G X b).vertices)
    (i j : TwinVertex (contract G X b) ys)
    (he : (twinGraph (contract G X b) ys).induced.Adj i j) :
    nameAt ys i.val = nameAt ys j.val ∨ G.toSimpleGraph.Adj (nameAt ys i.val) (nameAt ys j.val) ∨
      (nameAt ys i.val = b ∧ ∃ v ∈ X, G.toSimpleGraph.Adj v (nameAt ys j.val)) ∨
      (nameAt ys j.val = b ∧ ∃ v ∈ X, G.toSimpleGraph.Adj v (nameAt ys i.val)) := by
  rcases ((twinGraph_adj _ _ i j).mp he).2 with h | h
  · exact .inl h
  let a : {v // v ∈ (contract G X b).vertices} :=
    ⟨_,hy (nameAt_mem ys ((twinGraph_vertex _ _).mp i.property))⟩
  let c : {v // v ∈ (contract G X b).vertices} :=
    ⟨_,hy (nameAt_mem ys ((twinGraph_vertex _ _).mp j.property))⟩
  obtain ⟨hne,x,y,hxy,hx,hy'⟩ := (contract_adj G X b a c).mp h
  change contractName X b x.val = nameAt ys i.val at hx
  change contractName X b y.val = nameAt ys j.val at hy'
  rw [← hx,← hy']
  unfold contractName
  split <;> split
  · exact .inl rfl
  · rename_i hxi _
    exact .inr (.inr (.inl ⟨rfl,x.val,hxi,hxy⟩))
  · rename_i _ hyi
    exact .inr (.inr (.inr ⟨rfl,y.val,hyi,hxy.symm⟩))
  · exact .inr (.inl hxy)

theorem renameAt_marked (hb : b ∈ X) (hy : ys ⊆ (contract G X b).vertices)
    (r : TwinVertex (contract G X b) ys)
    (hc : IsFactorCritical (twinGraph (contract G X b) ys).induced)
    (i j : TwinVertex (contract G X b) ys)
    (hi : nameAt ys i.val = b)
    (he : s(i,j) ∈ afterEdges (twinGraph (contract G X b) ys) [r.val]) :
    renameAt G X ys b r.val i.val ∈ X ∧
      ((nameAt ys j.val = b ∧ renameAt G X ys b r.val i.val = b) ∨
      (nameAt ys j.val ≠ b ∧ G.toSimpleGraph.Adj (renameAt G X ys b r.val i.val) (nameAt ys j.val))) := by
  have hm := (matching_except_root _ r hc).1
  simp only [renameAt,hi,ite_true,mate_spec _ r i j hm he]
  apply attachment_spec G X b hb
  intro hj
  have hv := projected_edge G X ys b hy i j
    ((twinGraph (contract G X b) ys).induced.mem_edgeFinset.mp (hm.1 he))
  rcases hv with heq | hadj | h | h
  · exact (hj (heq.symm.trans hi)).elim
  · exact ⟨_,hi.symm ▸ hb,hadj⟩
  · exact h.2
  · exact (hj h.1).elim

theorem mergeNames_critical (xs : List ℕ)
    (hb : b ∈ X) (hX : X ⊆ xs)
    (hy : ys ⊆ (contract G X b).vertices) (hyb : b ∈ ys)
    (hc : IsFactorCritical (twinGraph (contract G X b) ys).induced)
    (hj : IsFactorCritical (twinGraph G xs).induced) :
    IsFactorCritical (twinGraph G (mergeNames G X ys b xs)).induced := by
  obtain ⟨hr,he⟩ := rootIndex_spec ys b hyb
  let r : TwinVertex (contract G X b) ys := ⟨_,(twinGraph_vertex _ _).mpr hr⟩
  obtain ⟨hm,hcov⟩ := matching_except_root _ r hc
  refine joinNames_critical G xs r (renameAt G X ys b r.val) hc hm hcov hj (hX hb) he ?_ ?_ ?_
  · intro i j h
    rcases projected_edge G X ys b hy i j h with h | h | ⟨h,v,hv,hv'⟩ | ⟨h,v,hv,hv'⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨h,v,hX hv,hv'⟩))
    · exact .inr (.inr (.inr ⟨h,v,hX hv,hv'⟩))
  · intro i _ hi
    simp [renameAt,hi]
  · intro i j _ hi h
    exact (renameAt_marked G X ys b hb hy r hc i j hi h).imp_left (fun h => hX h)

theorem mergeNames_cover (xs : List ℕ)
    (hb : b ∈ X) (hX : X ⊆ xs) (hx : xs ⊆ G.vertices)
    (hy : ys ⊆ (contract G X b).vertices) (hy' : (contract G X b).vertices ⊆ ys)
    (hc : IsFactorCritical (twinGraph (contract G X b) ys).induced) :
    G.vertices ⊆ mergeNames G X ys b xs ∧ mergeNames G X ys b xs ⊆ G.vertices := by
  have hyb := hy' ((mem_contract_vertices G X b).mpr ⟨hx (hX hb),.inl rfl⟩)
  obtain ⟨hr,he⟩ := rootIndex_spec ys b hyb
  let r : TwinVertex (contract G X b) ys := ⟨_,(twinGraph_vertex _ _).mpr hr⟩
  have keep (i : ℕ) (hi : nameAt ys i ≠ b) :
      renameAt G X ys b r.val i = nameAt ys i := by simp [renameAt,hi]
  unfold mergeNames joinNames
  constructor
  · intro v hv
    by_cases h : v ∈ X
    · exact List.mem_append_left _ (hX h)
    have hmem := hy' ((mem_contract_vertices G X b).mpr ⟨hv,.inr h⟩)
    obtain ⟨i,hi,heq⟩ := List.getElem_of_mem hmem
    have hu : nameAt ys i = v := by simp [nameAt,hi,heq]
    have hn : nameAt ys i ≠ b := fun he => h (hu ▸ (he.symm ▸ hb))
    have hne : i ≠ rootIndex ys b := by
      intro hi'
      exact hn (hi'.symm ▸ he)
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨i,(mem_joinIndices _ _).mpr ⟨hi,hne⟩,(keep i hn).trans hu⟩)
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hx h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨hlt,hne⟩ := (mem_joinIndices _ _).mp hi
    by_cases hmark : nameAt ys i = b
    · let x : TwinVertex (contract G X b) ys := ⟨i,(twinGraph_vertex _ _).mpr hlt⟩
      have hxr : x ≠ r := fun h => hne (congrArg Subtype.val h)
      have cov := (matching_except_root _ r hc).2
      obtain ⟨y,_,hexy⟩ := paired_of_covered cov x (mem_erase.mpr ⟨hxr,mem_univ _⟩)
      exact hx (hX (renameAt_marked G X ys b hb hy r hc x y hmark hexy).1)
    · rw [keep i hmark]
      exact ((mem_contract_vertices G X b).mp (hy (nameAt_mem ys hlt))).1

attribute [local fun_prop] ComputableInPolyTime.range_binary'

@[fun_prop] theorem rootIndex_polytime :
    ComputableInPolyTime (fun x : List ℕ × ℕ => rootIndex x.1 x.2)
      (encProd encNames encNat) encNat := by
  unfold rootIndex
  fun_prop

@[fun_prop] theorem joinIndices_polytime :
    ComputableInPolyTime (fun x : List ℕ × ℕ => joinIndices x.1 x.2)
      (encProd encNames encNat) encNames := by
  unfold joinIndices
  fun_prop

@[fun_prop] theorem attachment_polytime :
    ComputableInPolyTime (fun x : ((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ =>
      attachment x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd encGraph encNames) encNat) encNat) encNat := by
  unfold attachment
  fun_prop

abbrev LiftInput := ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ
abbrev encLift := encProd (encProd (encProd encGraph encNames) encNames) encNat

@[fun_prop] theorem renameAt_polytime :
    ComputableInPolyTime (fun x : (LiftInput × ℕ) × ℕ =>
      renameAt x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      (encProd (encProd encLift encNat) encNat) encNat := by
  have pick : ComputableInPolyTime (fun x : (ℕ × ℕ) × ℕ =>
      if x.1.1 = x.1.2 then x.2 else x.1.1)
      (encProd (encProd encNat encNat) encNat) encNat := by fun_prop
  have p := ComputableInPolyTime.fst (encProd encLift encNat) encNat
  have i := ComputableInPolyTime.snd (encProd encLift encNat) encNat
  have l := p.fst'
  have r := p.snd'
  have u := l.fst'.fst'
  have y := l.fst'.snd'
  have b := l.snd'
  have k := twinGraph_polytime.comp ((contract_polytime.comp (u.prod b)).prod y)
  have j := mate_polytime.comp ((k.prod r).prod i)
  have a := attachment_polytime.comp ((u.prod b).prod (nameAt_polytime.comp (y.prod j)))
  exact pick.comp (((nameAt_polytime.comp (y.prod i)).prod b).prod a)

@[fun_prop] theorem mergeNames_polytime :
    ComputableInPolyTime (fun x : LiftInput × List ℕ =>
      mergeNames x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      (encProd encLift encNames) encNames := by
  have l := ComputableInPolyTime.fst encLift encNames
  have xs := ComputableInPolyTime.snd encLift encNames
  have ys := l.fst'.snd'
  have r := rootIndex_polytime.comp (ys.prod l.snd')
  have ids := joinIndices_polytime.comp (ys.prod r)
  have p := ComputableInPolyTime.fst (encProd encLift encNames) encNat
  have i := ComputableInPolyTime.snd (encProd encLift encNames) encNat
  have h := renameAt_polytime.comp (((l.prod r).comp p).prod i)
  have mapped := ComputableInPolyTime.mapWithInput
    (f := fun x : LiftInput × List ℕ =>
      renameAt x.1.1.1.1 x.1.1.1.2 x.1.1.2 x.1.2 (rootIndex x.1.1.2 x.1.2)) ids h
  exact (ComputableInPolyTime.listAppend encNat).comp (xs.prod mapped)

end MAP.Backend
