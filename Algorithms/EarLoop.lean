/- SPDX-License-Identifier: Apache-2.0 -/
module

public import BlockExpansion
public import EndpointBackend
public import FlexEndpoint
public import PotentialBackend
public import RepairAll
public import MAP.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-!
# Bounded iteration of an ear selector

The two lists in a state contain active block names and purchased keys.
After every step both are filtered from input lists. Thus even a malformed
instance has a uniform bound on the encoding of each intermediate state.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Endpoint MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

abbrev EarState := List ℕ × List ℕ
abbrev encEarState := encProd encNames encNames
abbrev EarSelector := Input → List ℕ → List ℕ → EarState

def EarTime (pick : EarSelector) : Prop :=
  ComputableInPolyTime (fun x : (Input × List ℕ) × List ℕ => pick x.1.1 x.1.2 x.2)
    (encProd (encProd encInput encNames) encNames) encEarState

variable (pick : EarSelector) (I : Input) (S : List ℕ)

def normalizeEar (s : EarState) : EarState :=
  ((blockGraph I).vertices.filter fun v => decide (v ∈ s.1), listedKeys I.2.2 s.2)

def doneEar (I : Input) (A : List ℕ) : Bool :=
  (blockGraph I).vertices.all fun v => decide (v ∈ A)

def buyStep (p : Input × List ℕ) (s : EarState) : EarState :=
  normalizeEar p.1 (if doneEar p.1 s.1 then s else
    let z := pick p.1 s.1 p.2
    (s.1 ++ z.1,s.2 ++ z.2))

def buyStart (I : Input) (root : ℕ) : EarState := normalizeEar I ([root],[])

def purchases (root : ℕ) : List ℕ :=
  ((buyStep pick (I,S))^[(blockGraph I).vertices.length] (buyStart I root)).2

theorem normalizeEar_sublist (s : EarState) :
    (normalizeEar I s).1.Sublist (blockGraph I).vertices ∧
    (normalizeEar I s).2.Sublist (I.2.2.map Prod.fst) :=
  ⟨List.filter_sublist,listedKeys_sublist _ _⟩

theorem buyStep_sublist (root k : ℕ) :
    let s := (buyStep pick (I,S))^[k] (buyStart I root)
    s.1.Sublist (blockGraph I).vertices ∧ s.2.Sublist (I.2.2.map Prod.fst) := by
  cases k with
  | zero => exact normalizeEar_sublist I _
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact normalizeEar_sublist I _

@[fun_prop] theorem normalizeEar_polytime :
    ComputableInPolyTime (fun x : Input × EarState => normalizeEar x.1 x.2)
      (encProd encInput encEarState) encEarState := by
  unfold normalizeEar
  fun_prop

@[fun_prop] theorem doneEar_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => doneEar x.1 x.2)
      (encProd encInput encNames) encBool := by
  unfold doneEar
  fun_prop

theorem buyStep_polytime (ht : EarTime pick) :
    ComputableInPolyTime (fun x : (Input × List ℕ) × EarState => buyStep pick x.1 x.2)
      (encProd (encProd encInput encNames) encEarState) encEarState := by
  have p := ComputableInPolyTime.fst (encProd encInput encNames) encEarState
  have s := ComputableInPolyTime.snd (encProd encInput encNames) encEarState
  have c := doneEar_polytime.comp (p.fst'.prod s.fst')
  unfold EarTime at ht
  have z := ht.comp ((p.fst'.prod s.fst').prod p.snd')
  have app := ComputableInPolyTime.listAppend encNat
  have next := (app.comp (s.fst'.prod z.fst')).prod (app.comp (s.snd'.prod z.snd'))
  exact normalizeEar_polytime.comp (p.fst'.prod (ComputableInPolyTime.ite c s next))

theorem purchases_polytime (ht : EarTime pick) :
    ComputableInPolyTime (fun x : (Input × List ℕ) × ℕ => purchases pick x.1.1 x.1.2 x.2)
      (encProd (encProd encInput encNames) encNat) encNames := by
  let enc := encProd (encProd encInput encNames) encNat
  have hp := ComputableInPolyTime.fst (encProd encInput encNames) encNat
  have hv : ComputableInPolyTime (fun x : (Input × List ℕ) × ℕ => (blockGraph x.1.1).vertices)
      enc encNames := by unfold enc; fun_prop
  have he : ComputableInPolyTime (fun x : (Input × List ℕ) × ℕ => x.1.1.2.2.map Prod.fst)
      enc encNames := by unfold enc; fun_prop
  have hi : ComputableInPolyTime (fun x : (Input × List ℕ) × ℕ => buyStart x.1.1 x.2)
      enc encEarState := by unfold enc buyStart; fun_prop
  have hn := (ComputableInPolyTime.length encNat (encL := encNames)).comp hv
  have bound := (hv.prod he).polyBounded_length
  refine (ComputableInPolyTime.iterateWith (step := buyStep pick)
    hp hn hi (buyStep_polytime pick ht) bound ?_).snd'
  intro x k _
  obtain ⟨hl,hr⟩ := buyStep_sublist pick x.1.1 x.1.2 x.2 k
  simp only [encEarState,length_encProd]
  have h1 := length_encList_sublist encNat hl
  have h2 := length_encList_sublist encNat hr
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h1) 1) h2

set_option synthInstance.maxSize 512

variable (h : Valid I) (hi : (network I h).IsInstance)

/-- Mathematical potential on the particular expansion produced by
the algorithm, evaluated at a set of block names. -/
def price (A : Finset (network I h).Block) : ℕ :=
  Network.remainingCost (expansionGraph (blockGraph I)).induced (repBlock I h hi) A

/-- Required refinement of one computed purchase. The two output lists
give the newly visited blocks and the paid labels used by this ear. -/
def EarSpec (pick : EarSelector) : Prop :=
  ∀ (I : Input) (h : Valid I) (hi : (network I h).IsInstance) (A S : List ℕ),
    let U := decodeBlocks I A h
    let T := selection I.2.1 S
    let z := pick I A S
    U.Nonempty → U ≠ univ →
    IsFactorCritical (graph (network I h) U hi.2.1 (rowOrientation I h hi.2.1) T) →
    ∃ (L : List (Inactive (network I h) U × Bool)) (es : List (Entry I.2.2)),
      (L.map Prod.fst).Nodup ∧ Realized (network I h) U hi.2.1 (rowOrientation I h hi.2.1) T none L es ∧
      es.Nodup ∧ decodeBlocks I z.1 h = (L.map fun x => x.1.val).toFinset ∧
      selection I.2.2 z.2 = es.toFinset ∧
      price I h hi (U ∪ decodeBlocks I z.1 h) + (L.length + 1) ≤ price I h hi U

theorem decodeBlocks_append (A B : List ℕ) :
    decodeBlocks I (A ++ B) h = decodeBlocks I A h ∪ decodeBlocks I B h := by
  ext
  simp only [mem_decodeBlocks,List.mem_append,mem_union]

include hi in
theorem representatives_declared (b : (network I h).Block) :
    (representative I h b).val ∈ (blockGraph I).vertices :=
  (mem_blockGraph_vertices I h hi.2.1 _).mpr ⟨b,rfl⟩

include hi in
theorem doneEar_iff (A : List ℕ) : doneEar I A = true ↔ decodeBlocks I A h = univ := by
  rw [doneEar,List.all_eq_true]
  constructor
  · intro hdone
    exact eq_univ_of_forall (fun b => (mem_decodeBlocks I A h).mpr
      (of_decide_eq_true (hdone _ (representatives_declared I h hi b))))
  · intro hu i hi'
    obtain ⟨b,rfl⟩ := (mem_blockGraph_vertices I h hi.2.1 i).mp hi'
    exact decide_eq_true ((mem_decodeBlocks I A h).mp (hu.symm ▸ mem_univ b))

include hi in
theorem normalize_blocks (s : EarState) :
    decodeBlocks I (normalizeEar I s).1 h = decodeBlocks I s.1 h := by
  ext b
  simp [normalizeEar,representatives_declared I h hi b]

theorem normalize_purchases (s : EarState) :
    selection I.2.2 (normalizeEar I s).2 = selection I.2.2 s.2 :=
  selection_listedKeys _ _

include hi in
theorem buyStep_progress (hs : EarSpec pick) (B : Finset (Entry I.2.1))
    (hf : selection I.2.1 S ⊆ B) (s : EarState)
    (ha : (decodeBlocks I s.1 h).Nonempty)
    (hc : IsFactorCritical (graph (network I h) (decodeBlocks I s.1 h) hi.2.1
      (rowOrientation I h hi.2.1) (selection I.2.1 S)))
    (hp : (network I h).GoodOn hi.2.1 (decodeBlocks I s.1 h) (selection I.2.2 s.2) B) :
    let U := decodeBlocks I s.1 h
    let s' := buyStep pick (I,S) s
    let U' := decodeBlocks I s'.1 h
    U ⊆ U' ∧ (U = univ ∨ U.card < U'.card) ∧
      (network I h).GoodOn hi.2.1 U' (selection I.2.2 s'.2) B ∧
      (selection I.2.2 s'.2).card + price I h hi U' ≤
        (selection I.2.2 s.2).card + price I h hi U := by
  dsimp only [buyStep]
  rw [normalize_blocks I h hi,normalize_purchases]
  by_cases hu : decodeBlocks I s.1 h = univ
  · rw [ite_eq_left ((doneEar_iff I h hi s.1).mpr hu)]
    exact ⟨Subset.rfl,.inl hu,hp,le_rfl⟩
  rw [ite_eq_right (mt (doneEar_iff I h hi s.1).mp hu)]
  dsimp only
  obtain ⟨L,es,hb,hr,hn,hL,he,drop⟩ := hs I h hi s.1 S ha hu hc
  rw [decodeBlocks_append,selection_append,hL,he]
  rw [hL] at drop
  obtain ⟨cost,gain⟩ := hr.card_extension hb (selection I.2.2 s.2)
  have hl := List.length_pos_of_ne_nil hr.nonempty
  exact ⟨subset_union_left,.inr (by omega),Network.goodOn_realized hp hf hr hn hb,by omega⟩

include hi in
theorem buyRun (hs : EarSpec pick) (B : Finset (Entry I.2.1))
    (hf : selection I.2.1 S ⊆ B) (k : ℕ) (s : EarState)
    (hk : Fintype.card (network I h).Block ≤ (decodeBlocks I s.1 h).card + k)
    (ha : (decodeBlocks I s.1 h).Nonempty)
    (hc : IsFactorCritical (graph (network I h) (decodeBlocks I s.1 h) hi.2.1
      (rowOrientation I h hi.2.1) (selection I.2.1 S)))
    (hp : (network I h).GoodOn hi.2.1 (decodeBlocks I s.1 h) (selection I.2.2 s.2) B) :
    let q := selection I.2.2 (((buyStep pick (I,S))^[k] s).2)
    (network I h).Protected q B ∧ q.card ≤ (selection I.2.2 s.2).card +
      price I h hi (decodeBlocks I s.1 h) := by
  induction k generalizing s with
  | zero =>
    have hu := eq_univ_of_card (decodeBlocks I s.1 h)
      (le_antisymm (card_le_univ _) (by simpa using hk))
    rw [hu] at hp
    exact ⟨Network.protected_of_goodOn hp,Nat.le_add_right _ _⟩
  | succ k ih =>
    obtain ⟨hsub,hgain,hp',hcost⟩ := buyStep_progress pick I S h hi hs B hf s ha hc hp
    let s' := buyStep pick (I,S) s
    have hk' : Fintype.card (network I h).Block ≤ (decodeBlocks I s'.1 h).card + k := by
      rcases hgain with hdone | hlt
      · have hu : decodeBlocks I s'.1 h = univ :=
          eq_univ_of_forall (fun v => hsub (hdone.symm ▸ mem_univ v))
        rw [hu,card_univ]
        exact Nat.le_add_right _ _
      · unfold s'
        omega
    have hc' := factorCritical_mono (network I h) _ _ hi.2.1 _ _ hsub hc
    obtain ⟨hq,hb⟩ := ih s' hk' (ha.mono hsub) hc' hp'
    rw [Function.iterate_succ_apply]
    exact ⟨hq,hb.trans hcost⟩


include hi in
theorem purchases_spec (hs : EarSpec pick) (r : (network I h).Block)
    (hc : IsFactorCritical (graph (network I h) {r} hi.2.1
      (rowOrientation I h hi.2.1) (selection I.2.1 S))) :
    let root := (representative I h r).val
    let P := selection I.2.2 (purchases pick I S root)
    (network I h).Protected P (repairSet I S root) ∧
      2 * P.card + 3 ≤ 3 * Fintype.card (network I h).Block + descentCost (blockGraph I) := by
  let root := (representative I h r).val
  let B := repairSet I S root
  let s := buyStart I root
  have ha : decodeBlocks I s.1 h = {r} := by
    unfold s buyStart
    rw [normalize_blocks I h hi]
    exact decodeBlocks_singleton I h hi.2.1 r
  have he : selection I.2.2 s.2 = ∅ := by
    unfold s buyStart
    rw [normalize_purchases]
    ext
    simp
  have hf : selection I.2.1 S ⊆ B :=
    fun _ h' => (mem_repairSet_root I S h hi.2.1 r).mpr (.inl h')
  have hk : Fintype.card (network I h).Block ≤
      (decodeBlocks I s.1 h).card + (blockGraph I).vertices.length := by
    rw [← Fintype.card_congr (blockEquiv I h hi.2.1),Cslib.Complexity.Graph.card_vertexSubtype]
    exact (List.toFinset_card_le _).trans (Nat.le_add_left _ _)
  have hp : (network I h).GoodOn hi.2.1 (decodeBlocks I s.1 h) (selection I.2.2 s.2) B := by
    rw [ha]
    exact Network.goodOn_singleton _ _ _ _ _
      (fun _ h' => (mem_repairSet_root I S h hi.2.1 r).mpr (.inr h'))
  obtain ⟨prot,hcost⟩ := buyRun pick I S h hi hs B hf _ s hk (ha.symm ▸ singleton_nonempty r)
    (by rw [ha]; exact hc) hp

  have init := blockPotential_initial I h hi r
  rw [blockPotential_spec I _ h hi,decodeBlocks_singleton I h hi.2.1] at init
  simp only [he,ha,price,card_empty,Nat.zero_add] at hcost
  exact ⟨prot, (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hcost) 3).trans init⟩

def rootKey (I : Input) : ℕ := Separator.rowName (blockGraph I).vertices

@[fun_prop] theorem rootKey_polytime : ComputableInPolyTime rootKey encInput encNat := by
  unfold rootKey
  fun_prop

include hi in
theorem rootKey_spec : ∃ r : (network I h).Block, rootKey I = (representative I h r).val := by
  obtain ⟨b⟩ := (encoded_block_connected I h hi).nonempty
  have he := b.property
  have hm : rootKey I ∈ (blockGraph I).vertices := by
    unfold rootKey
    cases heq : (blockGraph I).vertices with
    | nil => simp [heq] at he
    | cons => exact List.mem_cons_self
  obtain ⟨r,hr⟩ := (mem_blockGraph_vertices I h hi.2.1 _).mp hm
  exact ⟨r,hr.symm⟩

def prepare (I : Input) : Prepared :=
  let r := rootKey I
  let flags := endpointFlags I [r]
  ((purchases pick I flags r,flags),r)

theorem prepare_polytime (ht : EarTime pick) :
    ComputableInPolyTime (prepare pick) encInput encPrepared := by
  have hflags : ComputableInPolyTime (fun I : Input => endpointFlags I [rootKey I])
      encInput encNames := by fun_prop
  have q := (purchases_polytime pick ht).comp
    ((ComputableInPolyTime.id'.prod hflags).prod rootKey_polytime)
  exact (q.prod hflags).prod rootKey_polytime

def solveWith (I : Input) : List ℕ :=
  let p := prepare pick I
  repairAll I p.1.1 p.1.2 p.2

/-- The only remaining input to this construction is a polynomial-time
choice of a paying ear in each nonterminal state. -/
theorem solveWith_spec (ht : EarTime pick) (hs : EarSpec pick) :
    PolySolver (solveWith pick) := by
  apply polySolver_of_preparation (prepare pick) (prepare_polytime pick ht)
  intro I h hi
  obtain ⟨r,hr⟩ := rootKey_spec I h hi
  dsimp only [prepare]
  rw [hr]
  obtain ⟨hc,flex⟩ := endpointFlags_singleton I h hi r
  obtain ⟨hp,cost⟩ := purchases_spec pick I _ h hi hs r hc
  obtain ⟨_,_,_,_,_,bound⟩ := computed_block_expansion I h hi
  exact ⟨hp,_,_,fun x hx => bound x (fun e => (hx.1 e).1) hx.2,flex,cost⟩

end MAP.Backend
