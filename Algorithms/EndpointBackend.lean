/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BlockBackend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Computing the endpoint graph and the candidate graphs for flexibility

Zero names the root. The inactive block named b contributes the names
2b + 1 and 2b + 2. A paid row connects the available attachments at
its two ends whenever their blocks remain distinct. All vertex names
are independent of the current list of flags.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Endpoint
open Cslib.Complexity Turing.MultiTapeTM

/-- Two consecutive positive names for each block. -/
def sideName (b : ℕ) (t : Bool) : ℕ := if t then b + b + 2 else b + b + 1

def sideNames (b : ℕ) : List ℕ := [sideName b false,sideName b true]

def pairsOf (xs ys : List ℕ) : List (ℕ × ℕ) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

variable (I : Input) (A S : List ℕ)

/-- Block names retained outside the active set. -/
def inactiveNames : List ℕ := (blockGraph I).vertices.filter fun b => decide (b ∉ A)

def endpointNames : List ℕ := 0 :: (inactiveNames I A).flatMap sideNames

/-- A block is rigid exactly when it is a genuine pair with its flag unset. -/
def rigid (b : ℕ) : Bool := I.2.1.any fun f => decide (f.2.1 = b ∧ f.1 ∉ S)

/-- The names available to an incidence at v. -/
def attachments (v : ℕ) : List ℕ :=
  let b := blockName I v
  if b ∈ A then [0]
  else if rigid I S b then [sideName b (decide (v ≠ b))] else sideNames b

/-- Identify the active blocks and keep all other block names distinct. -/
def attachmentTag (v : ℕ) : ℕ :=
  let b := blockName I v
  if b ∈ A then 0 else b + 1

/-- Possible directed realizations of one paid row in its recorded order. -/
def linkPairs (e : Row) : List (ℕ × ℕ) :=
  if attachmentTag I A e.2.1 = attachmentTag I A e.2.2 then []
  else pairsOf (attachments I A S e.2.1) (attachments I A S e.2.2)

/-- The matching pairs of the inactive blocks, in side order. -/
def endpointPairs : List (ℕ × ℕ) :=
  (inactiveNames I A).map fun b => (sideName b false,sideName b true)

/-- The matching is fixed while the flags change the paid attachments. -/
def endpointGraph : Cslib.Complexity.Graph :=
  ⟨endpointNames I A,endpointPairs I A ++ I.2.2.flatMap (linkPairs I A S)⟩

/-- Test one additional flag for each original free label. -/
def endpointCandidates : List (ℕ × Cslib.Complexity.Graph) :=
  I.2.1.map fun f => (f.1,endpointGraph I A (f.1 :: S))

section Time

abbrev EndpointInput := (Input × List ℕ) × List ℕ
abbrev encEndpointInput := encProd (encProd encInput encNames) encNames

@[fun_prop] theorem sideName_polytime :
    ComputableInPolyTime (fun x : ℕ × Bool => sideName x.1 x.2)
      (encProd encNat encBool) encNat := by
  unfold sideName
  fun_prop

@[fun_prop] theorem sideNames_polytime : ComputableInPolyTime sideNames encNat encNames := by
  unfold sideNames
  fun_prop

@[fun_prop] theorem pairsOf_polytime :
    ComputableInPolyTime (fun x : List ℕ × List ℕ => pairsOf x.1 x.2)
      (encProd encNames encNames) (encList (encProd encNat encNat)) := by
  unfold pairsOf
  fun_prop

@[fun_prop] theorem inactiveNames_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => inactiveNames x.1 x.2)
      (encProd encInput encNames) encNames := by
  unfold inactiveNames
  fun_prop

@[fun_prop] theorem endpointNames_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => endpointNames x.1 x.2)
      (encProd encInput encNames) encNames := by
  unfold endpointNames
  fun_prop

@[fun_prop] theorem rigid_polytime :
    ComputableInPolyTime (fun x : (Input × List ℕ) × ℕ => rigid x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNames) encNat) encBool := by
  unfold rigid
  fun_prop

@[fun_prop] theorem attachments_polytime :
    ComputableInPolyTime (fun x : EndpointInput × ℕ => attachments x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encEndpointInput encNat) encNames := by
  have hp := ComputableInPolyTime.fst encEndpointInput encNat
  have hv := ComputableInPolyTime.snd encEndpointInput encNat
  have hb := blockName_polytime.comp (hp.fst'.fst'.prod hv)
  have hr := rigid_polytime.comp ((hp.fst'.fst'.prod hp.snd').prod hb)
  have ht : ComputableInPolyTime (fun x : EndpointInput × ℕ =>
      decide (x.2 ≠ blockName x.1.1.1 x.2)) (encProd encEndpointInput encNat) encBool := by
    fun_prop
  have ha : ComputableInPolyTime (fun x : EndpointInput × ℕ =>
      decide (blockName x.1.1.1 x.2 ∈ x.1.1.2)) (encProd encEndpointInput encNat) encBool := by
    fun_prop
  have hs := sideName_polytime.comp (hb.prod ht)
  have hl := ComputableInPolyTime.cons' hs
    (ComputableInPolyTime.const (encOut := encNames) [])
  refine (ha.ite (ComputableInPolyTime.const (encOut := encNames) [0])
    (hr.ite hl (sideNames_polytime.comp hb))).of_enc_eq ?_
  intro x
  simp only [Function.comp_apply,decide_eq_true_eq,attachments]

@[fun_prop] theorem attachmentTag_polytime :
    ComputableInPolyTime (fun x : (Input × List ℕ) × ℕ => attachmentTag x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNames) encNat) encNat := by
  unfold attachmentTag
  fun_prop

@[fun_prop] theorem linkPairs_polytime :
    ComputableInPolyTime (fun x : EndpointInput × Row => linkPairs x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encEndpointInput encRow) (encList (encProd encNat encNat)) := by
  have hp := ComputableInPolyTime.fst encEndpointInput encRow
  have he := ComputableInPolyTime.snd encEndpointInput encRow
  have h₁ := attachmentTag_polytime.comp (hp.fst'.prod he.snd'.fst')
  have h₂ := attachmentTag_polytime.comp (hp.fst'.prod he.snd'.snd')
  have hx := attachments_polytime.comp (hp.prod he.snd'.fst')
  have hy := attachments_polytime.comp (hp.prod he.snd'.snd')
  refine ((h₁.beq h₂).ite (ComputableInPolyTime.const [])
    (pairsOf_polytime.comp (hx.prod hy))).of_enc_eq ?_
  intro x
  simp only [Function.comp_apply,beq_iff_eq,linkPairs]

@[fun_prop] theorem endpointPairs_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => endpointPairs x.1 x.2)
      (encProd encInput encNames) (encList (encProd encNat encNat)) := by
  unfold endpointPairs
  fun_prop

@[fun_prop] theorem endpointGraph_polytime :
    ComputableInPolyTime (fun x : EndpointInput => endpointGraph x.1.1 x.1.2 x.2)
      encEndpointInput encGraph := by
  unfold endpointGraph
  fun_prop

@[fun_prop] theorem endpointCandidates_polytime :
    ComputableInPolyTime (fun x : EndpointInput => endpointCandidates x.1.1 x.1.2 x.2)
      encEndpointInput (encList (encProd encNat encGraph)) := by
  have hp := ComputableInPolyTime.fst encEndpointInput encRow
  have hf := ComputableInPolyTime.snd encEndpointInput encRow
  have hi := ComputableInPolyTime.id' (encIn := encEndpointInput)
  exact ComputableInPolyTime.mapWithInput
    (f := fun x f => (f.1,endpointGraph x.1.1 x.1.2 (f.1 :: x.2)))
    hi.fst'.fst'.snd'.fst' (hf.fst'.prod (endpointGraph_polytime.comp
      (hp.fst'.prod (ComputableInPolyTime.cons' hf.fst' hp.snd'))))

end Time

/-- The declarations of the candidate family use precisely the original free keys. -/
theorem mem_endpointCandidates {j : ℕ} {H : Cslib.Complexity.Graph} :
    (j,H) ∈ endpointCandidates I A S ↔
      j ∈ I.2.1.map Prod.fst ∧ H = endpointGraph I A (j :: S) := by
  simp only [endpointCandidates,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨f,hf,rfl,rfl⟩
    exact ⟨⟨f,hf,rfl⟩,rfl⟩
  · rintro ⟨⟨f,hf,rfl⟩,rfl⟩
    exact ⟨f,hf,rfl,rfl⟩

@[simp] theorem endpointGraph_vertices : (endpointGraph I A S).vertices = endpointNames I A := rfl
@[simp] theorem root_mem_endpointNames : 0 ∈ endpointNames I A := List.mem_cons_self

@[simp] theorem sideName_ne_zero (b : ℕ) (t : Bool) : sideName b t ≠ 0 := by
  cases t <;> simp [sideName]

@[simp] theorem sideName_eq {b c : ℕ} {t u : Bool} :
    sideName b t = sideName c u ↔ b = c ∧ t = u := by
  cases t <;> cases u <;> simp [sideName] <;> omega

theorem mem_sideNames {v b : ℕ} :
    v ∈ sideNames b ↔ ∃ t : Bool, v = sideName b t := by
  simp [sideNames,Bool.exists_bool]

variable (h : Valid I) (hm : (network I h).FreeMatching)

/-- Interpret a list of block names on the mathematical block set. -/
def decodeBlocks : Finset (network I h).Block :=
  univ.filter fun b => (representative I h b).val ∈ A

@[simp] theorem mem_decodeBlocks {b : (network I h).Block} :
    b ∈ decodeBlocks I A h ↔ (representative I h b).val ∈ A := by
  simp [decodeBlocks]

/-- Orient a genuine pair with its first recorded endpoint on side false. -/
def rowOrientation : Orientation (network I h) where
  side v := decide (v.val ≠ blockName I v.val)
  separates := by
    intro f x y hxy
    have hx := ((network I h).blockOf_eq_pair hm (v := x) (f := f)).mpr
      (by rw [hxy]; exact Sym2.mem_mk_left ..)
    have hy := ((network I h).blockOf_eq_pair hm (v := y) (f := f)).mpr
      (by rw [hxy]; exact Sym2.mem_mk_right ..)
    have hne := (h.1.2 _ f.property).2.2
    have he := map_free I h f
    rw [hxy,Sym2.map_mk,Sym2.eq_iff] at he
    rw [blockName_spec I h hm,blockName_spec I h hm,hx,hy]
    change decide (x.val ≠ f.val.2.1) ≠ decide (y.val ≠ f.val.2.1)
    rcases he with he | he <;> simp [he.1,he.2,hne.symm]

abbrev EndpointPoint := Point (network I h) (decodeBlocks I A h)
abbrev EndpointVertex := {v // v ∈ endpointNames I A}

/-- Encode an abstract endpoint, independently of the flags. -/
def pointName : EndpointPoint I A h → ℕ
  | none => 0
  | some (b,t) => sideName (representative I h b.val).val t

include hm in
theorem pointName_injective : Function.Injective (pointName I A h) := by
  rintro (_|⟨b,t⟩) (_|⟨c,u⟩) he
  · rfl
  · exact False.elim (sideName_ne_zero _ _ he.symm)
  · exact False.elim (sideName_ne_zero _ _ he)
  · obtain ⟨hb,rfl⟩ := sideName_eq.mp he
    have hbc : b = c := Subtype.ext (representative_injective I h hm hb)
    rw [hbc]

include hm in
theorem mem_inactiveNames (i : ℕ) :
    i ∈ inactiveNames I A ↔
      ∃ b : Inactive (network I h) (decodeBlocks I A h), (representative I h b.val).val = i := by
  rw [inactiveNames,List.mem_filter,decide_eq_true_eq,mem_blockGraph_vertices I h hm]
  constructor
  · rintro ⟨⟨b,rfl⟩,hb⟩
    exact ⟨⟨b,fun h' => hb ((mem_decodeBlocks I A h).mp h')⟩,rfl⟩
  · rintro ⟨b,rfl⟩
    exact ⟨⟨b.val,rfl⟩,fun h' => b.property ((mem_decodeBlocks I A h).mpr h')⟩

include hm in
theorem mem_endpointNames (i : ℕ) :
    i ∈ endpointNames I A ↔ ∃ p : EndpointPoint I A h, pointName I A h p = i := by
  rw [endpointNames,List.mem_cons,List.mem_flatMap]
  constructor
  · rintro (rfl | ⟨b,hb,hi⟩)
    · exact ⟨none,rfl⟩
    obtain ⟨c,rfl⟩ := (mem_inactiveNames I A h hm b).mp hb
    obtain ⟨t,rfl⟩ := mem_sideNames.mp hi
    exact ⟨some (c,t),rfl⟩
  · rintro ⟨(_|⟨b,t⟩),rfl⟩
    · exact .inl rfl
    exact .inr ⟨_,(mem_inactiveNames I A h hm _).mpr ⟨b,rfl⟩,mem_sideNames.mpr ⟨t,rfl⟩⟩

/-- The inverse is used only in the correctness certificate. -/
noncomputable def endpointEquiv : EndpointPoint I A h ≃ EndpointVertex I A :=
  Equiv.ofBijective (fun p =>
    ⟨pointName I A h p,(mem_endpointNames I A h hm _).mpr ⟨p,rfl⟩⟩) (by
      constructor
      · exact fun _ _ he => pointName_injective I A h hm (congrArg Subtype.val he)
      · intro v
        obtain ⟨p,hp⟩ := (mem_endpointNames I A h hm _).mp v.property
        exact ⟨p,Subtype.ext hp⟩)

@[simp] theorem endpointEquiv_val (p : EndpointPoint I A h) :
    (endpointEquiv I A h hm p).val = pointName I A h p := rfl

@[simp] theorem endpointEquiv_root :
    endpointEquiv I A h hm none = ⟨0,root_mem_endpointNames I A⟩ := rfl

include hm in
/-- The scan for an unset free label singles out precisely the rigid pairs. -/
theorem rigid_false (b : (network I h).Block) :
    rigid I S (representative I h b).val = false ↔
      flexible (network I h) (selection I.2.1 S) (some b) := by
  rw [← Bool.not_eq_true,rigid,List.any_eq_true]
  simp only [decide_eq_true_eq]
  constructor
  · intro hn
    cases b with
    | inr v => trivial
    | inl f =>
      exact (mem_selection _ _).mpr (by
        by_contra hf
        exact hn ⟨f.val,f.property,rfl,hf⟩)
  · rintro hf ⟨r,hr,he,hout⟩
    let f : Entry I.2.1 := ⟨r,hr⟩
    have hb : (Sum.inl f : (network I h).Block) = b := representative_injective I h hm he
    rw [← hb] at hf
    exact hout ((mem_selection _ _ (e := f)).mp hf)

include hm in
theorem pointName_mem_sides (p : EndpointPoint I A h) (b : (network I h).Block) :
    pointName I A h p ∈ sideNames (representative I h b).val ↔
      tag (network I h) (decodeBlocks I A h) p = some b := by
  rcases p with _ | ⟨c,t⟩
  · simp [sideNames,pointName,tag,Ne.symm (sideName_ne_zero _ _)]
  rw [mem_sideNames]
  simp only [pointName,tag,sideName_eq,Option.some.injEq]
  exact ⟨fun ⟨_,he,_⟩ => representative_injective I h hm he,
    fun he => ⟨t,congrArg (fun a => (representative I h a).val) he,rfl⟩⟩

private theorem mem_selected_sides (r t : Bool) (i b : ℕ) :
    i ∈ (if r then [sideName b t] else sideNames b) ↔
      i = sideName b t ∨ i ∈ sideNames b ∧ r = false := by
  cases r
  · simp only [Bool.false_eq_true,↓reduceIte,and_true]
    exact ⟨Or.inr,fun h => h.elim (fun he => mem_sideNames.mpr ⟨t,he⟩) id⟩
  · simp

/-- An incidence can be attached at exactly the admitted points. -/
theorem mem_attachments (x : Vtx I) (p : EndpointPoint I A h) :
    pointName I A h p ∈ attachments I A S x.val ↔
      Admits (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S) x p := by
  let G := network I h
  let D := decodeBlocks I A h
  let b := G.blockOf hm x
  let t := (rowOrientation I h hm).side x
  let q := project G D hm (rowOrientation I h hm) x
  have hn : pointName I A h p = pointName I A h q ↔ p = q :=
    (pointName_injective I A h hm).eq_iff
  unfold attachments
  dsimp only
  rw [blockName_spec I h hm x]
  change pointName I A h p ∈
    (if (representative I h b).val ∈ A then [0] else
      if rigid I S (representative I h b).val then
        [sideName (representative I h b).val (decide (x.val ≠ (representative I h b).val))]
      else sideNames (representative I h b).val) ↔
    tag G D p = tag G D q ∧ (p = q ∨ flexible G (selection I.2.1 S) (tag G D p))
  by_cases hb : b ∈ D
  · have hq : q = none := (project_none _ _ _ _).mpr hb
    rw [ite_eq_left ((mem_decodeBlocks I A h).mp hb),List.mem_singleton,hq]
    change pointName I A h p = pointName I A h none ↔ _
    rw [(pointName_injective I A h hm).eq_iff]
    rcases p with _ | ⟨c,u⟩ <;> simp [tag]
  have hq : q = some (⟨b,hb⟩,t) := (project_some _ _ _ _).mpr ⟨rfl,rfl⟩
  have ht : decide (x.val ≠ (representative I h b).val) = t := by
    change _ = decide (x.val ≠ blockName I x.val)
    rw [blockName_spec I h hm]
  rw [ite_eq_right (mt (mem_decodeBlocks I A h).mpr hb),ht,mem_selected_sides,pointName_mem_sides I A h hm,rigid_false I S h hm]
  have htag : tag G D q = some b := by rw [hq]; rfl
  have hname : pointName I A h q = sideName (representative I h b).val t := by rw [hq]; rfl
  rw [← hname,hn,← htag]
  constructor
  · rintro (rfl | ⟨he,hf⟩)
    · exact ⟨rfl,.inl rfl⟩
    · exact ⟨he,.inr (he.symm ▸ hf)⟩
  · rintro ⟨he,hp | hf⟩
    · exact .inl hp
    · exact .inr ⟨he,he ▸ hf⟩

private def encodeTag : Option (network I h).Block → ℕ
  | none => 0
  | some b => (representative I h b).val + 1

include hm in
private theorem encodeTag_injective : Function.Injective (encodeTag I h) := by
  rintro (_|b) (_|c) he
  · rfl
  · contradiction
  · contradiction
  · exact congrArg some (representative_injective I h hm (Nat.succ.inj he))

private theorem tag_of_admits (x : Vtx I) (p : EndpointPoint I A h)
    (hx : Admits (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
      (selection I.2.1 S) x p) :
    attachmentTag I A x.val = encodeTag I h (tag (network I h) (decodeBlocks I A h) p) := by
  rw [hx.1,tag_project]
  unfold attachmentTag
  dsimp only
  rw [blockName_spec I h hm]
  by_cases hb : (network I h).blockOf hm x ∈ decodeBlocks I A h
  · rw [ite_eq_left hb,ite_eq_left ((mem_decodeBlocks I A h).mp hb)]
    rfl
  rw [ite_eq_right hb,ite_eq_right (mt (mem_decodeBlocks I A h).mpr hb)]
  rfl

private theorem mem_pairsOf {i j : ℕ} {xs ys : List ℕ} :
    (i,j) ∈ pairsOf xs ys ↔ i ∈ xs ∧ j ∈ ys := by
  simp [pairsOf]

private theorem mem_ordered_link (k : ℕ) (x y : Vtx I) (p q : EndpointPoint I A h) :
    (pointName I A h p,pointName I A h q) ∈ linkPairs I A S (k,x.val,y.val) ↔
      tag (network I h) (decodeBlocks I A h) p ≠ tag (network I h) (decodeBlocks I A h) q ∧
      Admits (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) (selection I.2.1 S) x p ∧
      Admits (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) (selection I.2.1 S) y q := by
  unfold linkPairs
  dsimp only
  have hiff {i : ℕ × ℕ} {L : List (ℕ × ℕ)} {P : Prop} [Decidable P] :
      i ∈ (if P then [] else L) ↔ ¬ P ∧ i ∈ L := by
    by_cases h : P <;> simp [h]
  rw [hiff,mem_pairsOf,mem_attachments I A S h hm,mem_attachments I A S h hm]
  refine and_congr_left fun hh => ?_
  rw [tag_of_admits I A S h hm x p hh.1,tag_of_admits I A S h hm y q hh.2,
    (encodeTag_injective I h hm).eq_iff]

/-- A paid row retains its own label, in either orientation, with all
and only the attachments permitted by the endpoint graph. -/
theorem linkPairs_spec (e : Entry I.2.2) (p q : EndpointPoint I A h) :
    ((pointName I A h p,pointName I A h q) ∈ linkPairs I A S e.val ∨
      (pointName I A h q,pointName I A h p) ∈ linkPairs I A S e.val) ↔
      Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S) p q e := by
  let x : Vtx I := ⟨e.val.2.1,(h.2.2 _ e.property).1⟩
  let y : Vtx I := ⟨e.val.2.2,(h.2.2 _ e.property).2.1⟩
  have he : (network I h).paid e = s(x,y) := rfl
  have he' : e.val = (e.val.1,x.val,y.val) := rfl
  rw [he',mem_ordered_link I A S h hm,mem_ordered_link I A S h hm]
  constructor
  · rintro (⟨hne,hx,hy⟩ | ⟨hne,hx,hy⟩)
    · exact ⟨hne,x,y,he,hx,hy⟩
    · exact ⟨hne.symm,y,x,he.trans Sym2.eq_swap,hy,hx⟩
  · rintro ⟨hne,a,b,hab,ha,hb⟩
    rcases Sym2.eq_iff.mp (he.symm.trans hab) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨hne,ha,hb⟩
    · exact .inr ⟨hne.symm,hb,ha⟩

include hm in
theorem mem_endpointPairs (p q : EndpointPoint I A h) :
    (pointName I A h p,pointName I A h q) ∈ endpointPairs I A ↔
      ∃ b : Inactive (network I h) (decodeBlocks I A h),
        p = some (b,false) ∧ q = some (b,true) := by
  rw [endpointPairs,List.mem_map]
  constructor
  · rintro ⟨i,hi,he⟩
    obtain ⟨b,rfl⟩ := (mem_inactiveNames I A h hm i).mp hi
    exact ⟨b,pointName_injective I A h hm (Prod.mk.inj he).1.symm,
      pointName_injective I A h hm (Prod.mk.inj he).2.symm⟩
  · rintro ⟨b,rfl,rfl⟩
    exact ⟨_,(mem_inactiveNames I A h hm _).mpr ⟨b,rfl⟩,rfl⟩

include hm in
theorem endpointPairs_spec {p q : EndpointPoint I A h} (hne : p ≠ q) :
    ((pointName I A h p,pointName I A h q) ∈ endpointPairs I A ∨
      (pointName I A h q,pointName I A h p) ∈ endpointPairs I A) ↔
      tag (network I h) (decodeBlocks I A h) p = tag (network I h) (decodeBlocks I A h) q := by
  rw [mem_endpointPairs I A h hm,mem_endpointPairs I A h hm]
  constructor
  · rintro (⟨b,rfl,rfl⟩ | ⟨b,rfl,rfl⟩) <;> rfl
  · intro ht
    rcases p with _ | ⟨b,t⟩ <;> rcases q with _ | ⟨c,u⟩
    · exact (hne rfl).elim
    · contradiction
    · contradiction
    have hbc : b = c := Subtype.ext (Option.some.inj ht)
    subst c
    cases t <;> cases u
    · exact (hne rfl).elim
    · exact .inl ⟨b,rfl,rfl⟩
    · exact .inr ⟨b,rfl,rfl⟩
    · exact (hne rfl).elim

/-- Adjacency of encoded points agrees with the graph used to prove
the flexibility and ear lemmas. -/
theorem endpointGraph_adj (p q : EndpointPoint I A h) :
    (endpointGraph I A S).induced.Adj (endpointEquiv I A h hm p) (endpointEquiv I A h hm q) ↔
      (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S)).Adj p q := by
  change (endpointGraph I A S).toSimpleGraph.Adj (pointName I A h p) (pointName I A h q) ↔ _
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj,(pointName_injective I A h hm).ne_iff]
  refine and_congr_right fun hne => ?_
  simp only [endpointGraph,List.mem_append,List.mem_flatMap]
  rw [← endpointPairs_spec I A h hm hne]
  constructor
  · rintro ((hp | ⟨e,he,hp⟩) | (hq | ⟨e,he,hq⟩))
    · exact .inl (.inl hp)
    · exact .inr ⟨⟨e,he⟩,(linkPairs_spec I A S h hm _ p q).mp (.inl hp)⟩
    · exact .inl (.inr hq)
    · exact .inr ⟨⟨e,he⟩,(linkPairs_spec I A S h hm _ p q).mp (.inr hq)⟩
  · rintro ((hp | hq) | ⟨e,he⟩)
    · exact .inl (.inl hp)
    · exact .inr (.inl hq)
    rcases (linkPairs_spec I A S h hm e p q).mpr he with hp | hq
    · exact .inl (.inr ⟨_,e.property,hp⟩)
    · exact .inr (.inr ⟨_,e.property,hq⟩)

/-- One fixed equivalence is an isomorphism for every choice of flags. -/
noncomputable def endpointIso :
    graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
      (selection I.2.1 S) ≃g (endpointGraph I A S).induced where
  toEquiv := endpointEquiv I A h hm
  map_rel_iff' := fun {p q} => endpointGraph_adj I A S h hm p q

include h in
/-- Each candidate adds exactly the flag associated with its key. -/
theorem selection_flag (f : Entry I.2.1) :
    selection I.2.1 (f.val.1 :: S) = insert f (selection I.2.1 S) := by
  ext g
  rw [mem_selection,List.mem_cons,mem_insert,mem_selection,(key_injective h.1).eq_iff]

include hm in
/-- Testing a candidate preserves every existing adjacency on the
common declared vertex type. -/
theorem endpointGraph_mono {T : List ℕ} (hST : S ⊆ T) :
    (endpointGraph I A S).induced ≤ (endpointGraph I A T).induced := by
  intro u v huv
  obtain ⟨p,rfl⟩ := (endpointEquiv I A h hm).surjective u
  obtain ⟨q,rfl⟩ := (endpointEquiv I A h hm).surjective v
  apply (endpointGraph_adj I A T h hm p q).mpr
  exact monotone (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
    (show selection I.2.1 S ⊆ selection I.2.1 T from
      fun _ hx => (mem_selection _ _).mpr (hST ((mem_selection _ _).mp hx)))
    ((endpointGraph_adj I A S h hm p q).mp huv)

/-! ## Edge lists indexed by mathematical flag sets -/

include h in
theorem selection_free_keys (T : Finset (Entry I.2.1)) :
    selection I.2.1 (T.toList.map fun f => f.val.1) = T := by
  ext f
  rw [mem_selection,List.mem_map]
  constructor
  · rintro ⟨g,hg,he⟩
    exact key_injective h.1 he ▸ mem_toList.mp hg
  · exact fun hf => ⟨f,mem_toList.mpr hf,rfl⟩

theorem endpointGraph_congr {T : List ℕ}
    (he : selection I.2.1 S = selection I.2.1 T) :
    endpointGraph I A S = endpointGraph I A T := by
  have hr : rigid I S = rigid I T := by
    funext b
    rw [Bool.eq_iff_iff,rigid,rigid,List.any_eq_true,List.any_eq_true]
    simp only [decide_eq_true_eq]
    have hk (f : Row) (hf : f ∈ I.2.1) : f.1 ∈ S ↔ f.1 ∈ T := by
      let g : Entry I.2.1 := ⟨f,hf⟩
      change g.val.1 ∈ S ↔ g.val.1 ∈ T
      rw [← mem_selection,he,mem_selection]
    exact ⟨fun ⟨f,hf,hb,hs⟩ => ⟨f,hf,hb,mt (hk f hf).mpr hs⟩,
      fun ⟨f,hf,hb,ht⟩ => ⟨f,hf,hb,mt (hk f hf).mp ht⟩⟩
  have ha : attachments I A S = attachments I A T := by
    funext v
    unfold attachments
    rw [hr]
  have hl : linkPairs I A S = linkPairs I A T := by
    funext e
    unfold linkPairs
    rw [ha]
  rw [endpointGraph,endpointGraph,hl]

/-- A common edge-list family for the correctness proof of the flag loop.
The running algorithm uses the supplied list without changing its order. -/
noncomputable def endpointEdges (T : Finset (Entry I.2.1)) : List (ℕ × ℕ) :=
  (endpointGraph I A (T.toList.map fun f => f.val.1)).edges

include h in
theorem endpointGraph_spec :
    endpointGraph I A S =
      ⟨endpointNames I A,endpointEdges I A (selection I.2.1 S)⟩ :=
  endpointGraph_congr I A S (selection_free_keys I h _).symm

theorem endpointEdges_adj (T : Finset (Entry I.2.1)) (p q : EndpointPoint I A h) :
    (Cslib.Complexity.Graph.mk (endpointNames I A) (endpointEdges I A T)).induced.Adj
      (endpointEquiv I A h hm p) (endpointEquiv I A h hm q) ↔
      (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) T).Adj p q := by
  have he := endpointGraph_adj I A (T.toList.map fun f => f.val.1) h hm p q
  rw [selection_free_keys I h T] at he
  exact he

/-- The family considered by the flexibility loop has a fixed vertex type. -/
noncomputable abbrev endpointFamily (T : Finset (Entry I.2.1)) : SimpleGraph (EndpointVertex I A) :=
  (Cslib.Complexity.Graph.mk (endpointNames I A) (endpointEdges I A T)).induced

include hm in
theorem endpointEdges_mono : Monotone (endpointFamily I A) := by
  intro T U hTU u v huv
  obtain ⟨p,rfl⟩ := (endpointEquiv I A h hm).surjective u
  obtain ⟨q,rfl⟩ := (endpointEquiv I A h hm).surjective v
  exact (endpointEdges_adj I A h hm U p q).mpr
    (monotone _ _ _ _ hTU ((endpointEdges_adj I A h hm T p q).mp huv))

include h in
theorem endpointCandidates_spec (c : ℕ × Cslib.Complexity.Graph) :
    c ∈ endpointCandidates I A S ↔
      ∃ f : Entry I.2.1, c = (f.val.1,Cslib.Complexity.Graph.mk (endpointNames I A)
        (endpointEdges I A (insert f (selection I.2.1 S)))) := by
  have hg (f : Entry I.2.1) : endpointGraph I A (f.val.1 :: S) =
      ⟨endpointNames I A,endpointEdges I A (insert f (selection I.2.1 S))⟩ := by
    rw [endpointGraph_spec I A _ h,selection_flag I S h]
  rw [endpointCandidates,List.mem_map]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨⟨f,hf⟩,Prod.ext rfl (hg ⟨f,hf⟩)⟩
  · rintro ⟨f,rfl⟩
    exact ⟨f.val,f.property,Prod.ext rfl (hg f)⟩

/-! ## The fixed matching used by the flexibility loop -/

open Cslib.Combinatorics.HamiltonianAndGallai

-- Composite instance for two sides of a subtype of a sum of table subtypes.
set_option synthInstance.maxSize 512

noncomputable def endpointMatching : Finset (Sym2 (EndpointVertex I A)) :=
  (matching (network I h) (decodeBlocks I A h)).map (endpointEquiv I A h hm).toEmbedding.sym2Map

theorem endpointMatching_ok (T : Finset (Entry I.2.1)) :
    IsEdgeMatching (endpointFamily I A T) (endpointMatching I A h hm) :=
  (MAP.Matching.matching_map_iff (G := endpointFamily I A T)
    (H := graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) T)
    (endpointEquiv I A h hm).toEmbedding
    (fun p q => (endpointEdges_adj I A h hm T p q).symm)).mpr
      (matching_ok _ _ _ _ _)

theorem endpointMatching_card :
    2 * (endpointMatching I A h hm).card + 1 = Fintype.card (EndpointVertex I A) := by
  rw [endpointMatching,card_map,← Fintype.card_congr (endpointEquiv I A h hm)]
  exact matching_card _ _

theorem endpointMatching_root :
    (⟨0,root_mem_endpointNames I A⟩ : EndpointVertex I A) ∉
      matchedFinset (endpointMatching I A h hm) := by
  rw [endpointMatching,MAP.Matching.matched_map,← endpointEquiv_root I A h hm]
  exact fun hv => matching_misses_root _ _ ((mem_map' _).mp hv)

/-- A newly required attachment can be supplied by one of the tested
free labels, even in the graph on binary names. -/
theorem endpointFamily_supply :
    MAP.Flexibility.SuppliesEdge (endpointFamily I A) (endpointMatching I A h hm)
      ⟨0,root_mem_endpointNames I A⟩ := by
  intro T D F _ b _ u z hbu hu hbz huz _ hout
  obtain ⟨p,rfl⟩ := (endpointEquiv I A h hm).surjective b
  obtain ⟨q,rfl⟩ := (endpointEquiv I A h hm).surjective u
  obtain ⟨w,rfl⟩ := (endpointEquiv I A h hm).surjective z
  have hpq : s(p,q) ∈ matching (network I h) (decodeBlocks I A h) :=
    (mem_map' (endpointEquiv I A h hm).toEmbedding.sym2Map).mp hbu
  have hn : q ≠ w := fun he => hout (he ▸ hu)
  obtain ⟨j,hj⟩ := supply _ _ _ _ T hpq ((endpointEdges_adj I A h hm T p w).mp hbz)
    hn (fun ha => huz ((endpointEdges_adj I A h hm T q w).mpr ha))
  exact ⟨j,(endpointEdges_adj I A h hm _ q w).mpr hj⟩

include hm in
theorem endpointFamily_connected (hA : (decodeBlocks I A h).Nonempty)
    (hfull : (network I h).Feasible univ) (T : Finset (Entry I.2.1)) :
    (endpointFamily I A T).Connected := by
  let f : graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) T →g
      endpointFamily I A T := {
    toFun := endpointEquiv I A h hm
    map_rel' := fun {p q} => (endpointEdges_adj I A h hm T p q).mpr }
  exact (connected _ _ _ _ T hA hfull).map f (endpointEquiv I A h hm).surjective

end MAP.Backend
