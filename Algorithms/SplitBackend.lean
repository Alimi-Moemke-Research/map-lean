/- SPDX-License-Identifier: Apache-2.0 -/
module

public import EndpointBackend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Splitting the endpoint root at two prescribed paid labels

Double the names of all old points, keeping zero for the old root.
The new terminal has name one. Keep every edge away from the root,
and retain root incidences of the first label at one and of the
second label at zero. Labels are tested before discarding orientations.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Endpoint
open Cslib.Complexity Turing.MultiTapeTM

variable (I : Input) (A S : List ℕ)

/-- Names of the old points together with one new terminal. -/
def splitNames : List ℕ := 1 :: (endpointNames I A).map (fun i => i + i)

/-- The possible ordered realizations of one paid key. -/
def keyedLinks (k : ℕ) : List (ℕ × ℕ) :=
  (I.2.2.filter fun r => decide (r.1 = k)).flatMap (linkPairs I A S)

/-- Collect the opposite ends of root incidences in both orientations. -/
def rootEnds (es : List (ℕ × ℕ)) : List ℕ :=
  (es.filter fun e => decide (e.1 = 0)).map Prod.snd ++
  (es.filter fun e => decide (e.2 = 0)).map Prod.fst

def internalEdges (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (es.filter fun e => decide (e.1 ≠ 0 ∧ e.2 ≠ 0)).map fun e => (e.1 + e.1,e.2 + e.2)

def terminalEdges (t : ℕ) (xs : List ℕ) : List (ℕ × ℕ) :=
  (xs.filter fun x => decide (x ≠ 0)).map fun x => (t,x + x)

/-- A split with the first prescribed key at the new terminal and
the second at the old root. -/
def splitGraph (e f : ℕ) : Cslib.Complexity.Graph :=
  ⟨splitNames I A,internalEdges (endpointGraph I A S).edges ++
    terminalEdges 1 (rootEnds (keyedLinks I A S e)) ++
    terminalEdges 0 (rootEnds (keyedLinks I A S f))⟩

section Time

abbrev SplitInput := EndpointInput × (ℕ × ℕ)
abbrev encSplitInput := encProd encEndpointInput (encProd encNat encNat)

@[fun_prop] theorem splitNames_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => splitNames x.1 x.2)
      (encProd encInput encNames) encNames := by
  unfold splitNames
  fun_prop

@[fun_prop] theorem keyedLinks_polytime :
    ComputableInPolyTime (fun x : EndpointInput × ℕ => keyedLinks x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encEndpointInput encNat) encEdgeList := by
  have hl : ComputableInPolyTime (fun x : EndpointInput × ℕ =>
      x.1.1.1.2.2.filter fun r => decide (r.1 = x.2))
      (encProd encEndpointInput encNat) encTable := by fun_prop
  exact ComputableInPolyTime.flatMapWith linkPairs_polytime (ComputableInPolyTime.fst _ _) hl

@[fun_prop] theorem rootEnds_polytime :
    ComputableInPolyTime rootEnds encEdgeList encNames := by
  unfold rootEnds
  fun_prop

@[fun_prop] theorem internalEdges_polytime :
    ComputableInPolyTime internalEdges encEdgeList encEdgeList := by
  unfold internalEdges
  fun_prop

@[fun_prop] theorem terminalEdges_polytime :
    ComputableInPolyTime (fun x : ℕ × List ℕ => terminalEdges x.1 x.2)
      (encProd encNat encNames) encEdgeList := by
  unfold terminalEdges
  fun_prop

@[fun_prop] theorem splitGraph_polytime :
    ComputableInPolyTime (fun x : SplitInput => splitGraph x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)
      encSplitInput encGraph := by
  have hp := ComputableInPolyTime.fst encEndpointInput (encProd encNat encNat)
  have hk := ComputableInPolyTime.snd encEndpointInput (encProd encNat encNat)
  have ha := ComputableInPolyTime.listAppend (encProd encNat encNat)
  have hv := splitNames_polytime.comp hp.fst'
  have hi := internalEdges_polytime.comp (encGraph_edges_polyTime (endpointGraph_polytime.comp hp))
  have he := terminalEdges_polytime.comp ((ComputableInPolyTime.const 1).prod
    (rootEnds_polytime.comp (keyedLinks_polytime.comp (hp.prod hk.fst'))))
  have hf := terminalEdges_polytime.comp ((ComputableInPolyTime.const 0).prod
    (rootEnds_polytime.comp (keyedLinks_polytime.comp (hp.prod hk.snd'))))
  exact encGraph_mk_polyTime hv (ha.comp ((ha.comp (hi.prod he)).prod hf))

end Time

@[simp] theorem splitGraph_vertices (e f : ℕ) :
    (splitGraph I A S e f).vertices = splitNames I A := rfl

theorem mem_rootEnds {es : List (ℕ × ℕ)} {i : ℕ} :
    i ∈ rootEnds es ↔ (0,i) ∈ es ∨ (i,0) ∈ es := by
  simp only [rootEnds,List.mem_append,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro (⟨⟨x,y⟩,⟨h,hx⟩,hy⟩ | ⟨⟨x,y⟩,⟨h,hy⟩,hx⟩)
    · exact .inl ((Prod.ext hx hy : (x,y) = (0,i)) ▸ h)
    · exact .inr ((Prod.ext hx hy : (x,y) = (i,0)) ▸ h)
  · rintro (h|h)
    · exact .inl ⟨(0,i),⟨h,rfl⟩,rfl⟩
    · exact .inr ⟨(i,0),⟨h,rfl⟩,rfl⟩

private theorem mem_internal {es : List (ℕ × ℕ)} {i j : ℕ} :
    (i + i,j + j) ∈ internalEdges es ↔ (i,j) ∈ es ∧ i ≠ 0 ∧ j ≠ 0 := by
  rw [internalEdges,List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,h,he⟩
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    have hex : x = i := by omega
    have hey : y = j := by omega
    subst x y
    exact ⟨(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2⟩
  · rintro ⟨h,h'⟩
    exact ⟨(i,j),List.mem_filter.mpr ⟨h,decide_eq_true h'⟩,rfl⟩

private theorem internal_nonzero {es : List (ℕ × ℕ)} {i j : ℕ}
    (h : (i,j) ∈ internalEdges es) : 1 < i ∧ 1 < j := by
  obtain ⟨⟨x,y⟩,h,he⟩ := List.mem_map.mp h
  have hn := of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨hx,hy⟩ := Prod.mk.inj he
  dsimp only at hn hx hy
  omega

private theorem mem_terminal {xs : List ℕ} {t i j : ℕ} :
    (i,j + j) ∈ terminalEdges t xs ↔ i = t ∧ j ∈ xs ∧ j ≠ 0 := by
  rw [terminalEdges,List.mem_map]
  constructor
  · rintro ⟨x,h,he⟩
    obtain ⟨ht,hj⟩ := Prod.mk.inj he
    have hex : x = j := by omega
    subst x
    exact ⟨ht.symm,(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2⟩
  · rintro ⟨rfl,h,h'⟩
    exact ⟨j,List.mem_filter.mpr ⟨h,decide_eq_true h'⟩,rfl⟩

private theorem terminal_bounds {xs : List ℕ} {t i j : ℕ}
    (h : (i,j) ∈ terminalEdges t xs) : i = t ∧ 1 < j := by
  obtain ⟨x,h,he⟩ := List.mem_map.mp h
  have hn := of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨hi,hj⟩ := Prod.mk.inj he
  exact ⟨hi.symm,by omega⟩

/-- Away from both terminals the graph is unchanged up to doubling. -/
theorem splitGraph_internal (e f : ℕ) {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) :
    (splitGraph I A S e f).toSimpleGraph.Adj (i + i) (j + j) ↔
      (endpointGraph I A S).toSimpleGraph.Adj i j := by
  rw [Graph.toSimpleGraph_adj,Graph.toSimpleGraph_adj]
  have hne : i + i ≠ j + j ↔ i ≠ j := by omega
  have hi0 : i + i ≠ 0 := by omega
  have hi1 : i + i ≠ 1 := by omega
  have hj0 : j + j ≠ 0 := by omega
  have hj1 : j + j ≠ 1 := by omega
  simp only [splitGraph,hne,List.mem_append,mem_internal,mem_terminal,hi0,hi1,hj0,hj1,
    false_and,or_false]
  tauto

private theorem splitGraph_terminal (e f t j : ℕ) (ht : t = 0 ∨ t = 1) :
    (splitGraph I A S e f).toSimpleGraph.Adj t (j + j) ↔
      j ∈ rootEnds (keyedLinks I A S (if t = 1 then e else f)) ∧ j ≠ 0 := by
  rw [Graph.toSimpleGraph_adj]
  simp only [splitGraph,List.mem_append]
  constructor
  · rintro ⟨_,((h|h)|h)|((h|h)|h)⟩
    · have := (internal_nonzero h).1
      omega
    · obtain ⟨rfl,hj⟩ := mem_terminal.mp h
      exact hj
    · obtain ⟨rfl,hj⟩ := mem_terminal.mp h
      exact hj
    · have := (internal_nonzero h).2
      omega
    · have := (terminal_bounds h).2
      omega
    · have := (terminal_bounds h).2
      omega
  · rintro ⟨h,hj⟩
    refine ⟨by omega,Or.inl ?_⟩
    rcases ht with rfl | rfl
    · exact .inr (mem_terminal.mpr ⟨rfl,h,hj⟩)
    · exact .inl (.inr (mem_terminal.mpr ⟨rfl,h,hj⟩))

variable (h : Valid I) (hm : (network I h).FreeMatching)

include h in
theorem keyedLinks_eq (e : Entry I.2.2) {i j : ℕ} :
    (i,j) ∈ keyedLinks I A S e.val.1 ↔ (i,j) ∈ linkPairs I A S e.val := by
  rw [keyedLinks,List.mem_flatMap]
  constructor
  · rintro ⟨row,hr,he⟩
    obtain ⟨hr,hk⟩ := List.mem_filter.mp hr
    have eq : (⟨row,hr⟩ : Entry I.2.2) = e := key_injective h.2 (of_decide_eq_true hk)
    rwa [← eq]
  · exact fun he => ⟨e.val,List.mem_filter.mpr ⟨e.property,decide_eq_true rfl⟩,he⟩

theorem rootEnds_spec (e : Entry I.2.2) (p : EndpointPoint I A h) :
    pointName I A h p ∈ rootEnds (keyedLinks I A S e.val.1) ↔
    Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) (selection I.2.1 S)
      none p e := by
  rw [mem_rootEnds,keyedLinks_eq I A S h e,keyedLinks_eq I A S h e]
  exact linkPairs_spec I A S h hm e none p

abbrev SplitVertex := {v // v ∈ splitNames I A}

def splitName : Option (EndpointPoint I A h) → ℕ
  | none => 1
  | some p => pointName I A h p + pointName I A h p

include hm in
theorem splitName_injective : Function.Injective (splitName I A h) := by
  rintro (_|p) (_|q) he
  · rfl
  · simp only [splitName] at he
    omega
  · simp only [splitName] at he
    omega
  · simp only [splitName] at he
    exact congrArg some (pointName_injective I A h hm (by omega))

include hm in
theorem mem_splitNames (i : ℕ) :
    i ∈ splitNames I A ↔ ∃ p : Option (EndpointPoint I A h), splitName I A h p = i := by
  rw [splitNames,List.mem_cons,List.mem_map]
  constructor
  · rintro (rfl | ⟨v,hv,rfl⟩)
    · exact ⟨none,rfl⟩
    obtain ⟨p,rfl⟩ := (mem_endpointNames I A h hm v).mp hv
    exact ⟨some p,rfl⟩
  · rintro ⟨(_|p),rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,(mem_endpointNames I A h hm _).mpr ⟨p,rfl⟩,rfl⟩

noncomputable def splitEquiv : Option (EndpointPoint I A h) ≃ SplitVertex I A :=
  Equiv.ofBijective (fun p =>
    ⟨splitName I A h p,(mem_splitNames I A h hm _).mpr ⟨p,rfl⟩⟩) (by
      constructor
      · exact fun _ _ he => splitName_injective I A h hm (congrArg Subtype.val he)
      · intro v
        obtain ⟨p,hp⟩ := (mem_splitNames I A h hm _).mp v.property
        exact ⟨p,Subtype.ext hp⟩)

@[simp] theorem splitEquiv_val (p : Option (EndpointPoint I A h)) :
    (splitEquiv I A h hm p).val = splitName I A h p := rfl

variable (e f : Entry I.2.2)

/-- The abstract split graph on the endpoint type with one new terminal. -/
def labelAdj : Option (EndpointPoint I A h) → Option (EndpointPoint I A h) → Prop
  | none, none => False
  | none, some p | some p, none =>
    Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) (selection I.2.1 S) none p e
  | some none, some p | some p, some none =>
    Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) (selection I.2.1 S) none p f
  | some (some p), some (some q) =>
    (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
      (selection I.2.1 S)).Adj (some p) (some q)

def labelGraph : SimpleGraph (Option (EndpointPoint I A h)) where
  Adj := labelAdj I A S h hm e f
  symm := ⟨by
    rintro (_|(_|p)) (_|(_|q)) he
    all_goals first | exact he | exact SimpleGraph.Adj.symm he⟩
  loopless := ⟨by
    rintro (_|(_|p)) he
    · exact he
    · exact he.1 rfl
    · exact he.1 rfl⟩

instance labelGraphDecidable : DecidableRel (labelGraph I A S h hm e f).Adj := by
  rintro (_|(_|p)) (_|(_|q))
  all_goals
    simp only [labelGraph,labelAdj]
    infer_instance

theorem labelGraph_new (p : EndpointPoint I A h) :
    (labelGraph I A S h hm e f).Adj none (some p) ↔
      Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S) none p e := by
  cases p <;> rfl

theorem labelGraph_root (p : EndpointPoint I A h) :
    (labelGraph I A S h hm e f).Adj (some none) (some p) ↔
      Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S) none p f := by
  cases p <;> rfl

theorem labelGraph_no_root : ¬ (labelGraph I A S h hm e f).Adj none (some none) :=
  fun he => ((labelGraph_new I A S h hm e f none).mp he).1 rfl

theorem labelGraph_internal (p q : EndpointPoint I A h) (hp : p ≠ none) (hq : q ≠ none) :
    (labelGraph I A S h hm e f).Adj (some p) (some q) ↔
      (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S)).Adj p q := by
  cases p <;> cases q <;> first | contradiction | rfl

theorem labelGraph_project (p q : EndpointPoint I A h) :
    (labelGraph I A S h hm e f).Adj (some p) (some q) →
      (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S)).Adj p q := by
  intro he
  by_cases hp : p = none
  · subst p
    have hl := (labelGraph_root I A S h hm e f q).mp he
    exact ⟨fun h => hl.1 (congrArg _ h),.inr ⟨f,hl⟩⟩
  by_cases hq : q = none
  · subst q
    have hl := (labelGraph_root I A S h hm e f p).mp he.symm
    exact SimpleGraph.Adj.symm ⟨Ne.symm hp,.inr ⟨f,hl⟩⟩
  exact (labelGraph_internal I A S h hm e f p q hp hq).mp he

private theorem terminal_spec (t : ℕ) (ht : t = 0 ∨ t = 1) (p : EndpointPoint I A h) :
    (splitGraph I A S e.val.1 f.val.1).toSimpleGraph.Adj t
        (pointName I A h p + pointName I A h p) ↔
      Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm) (selection I.2.1 S)
        none p (if t = 1 then e else f) := by
  rw [splitGraph_terminal _ _ _ _ _ _ _ ht]
  have hi : (if t = 1 then e.val.1 else f.val.1) = (if t = 1 then e else f).val.1 := by
    split <;> rfl
  rw [hi,rootEnds_spec I A S h hm]
  refine and_iff_left_of_imp ?_
  intro hl hzero
  have hp : p = none := pointName_injective I A h hm hzero
  exact hl.1 (congrArg _ hp.symm)

/-- The vertex correspondence preserves and reflects every edge,
including the two prescribed types of incidence at the split root. -/
theorem splitGraph_adj (p q : Option (EndpointPoint I A h)) :
    (splitGraph I A S e.val.1 f.val.1).induced.Adj
      (splitEquiv I A h hm p) (splitEquiv I A h hm q) ↔ (labelGraph I A S h hm e f).Adj p q := by
  change (splitGraph I A S e.val.1 f.val.1).toSimpleGraph.Adj
    (splitName I A h p) (splitName I A h q) ↔ _
  rcases p with _ | p
  · rcases q with _ | q
    · exact iff_of_false (fun he => he.ne rfl) (fun he => he.ne rfl)
    · rw [labelGraph_new]
      exact terminal_spec I A S h hm e f 1 (.inr rfl) q
  rcases q with _ | q
  · rw [SimpleGraph.adj_comm,SimpleGraph.adj_comm (labelGraph _ _ _ _ _ _ _),labelGraph_new]
    exact terminal_spec I A S h hm e f 1 (.inr rfl) p
  by_cases hp : p = none
  · subst p
    rw [labelGraph_root]
    exact terminal_spec I A S h hm e f 0 (.inl rfl) q
  by_cases hq : q = none
  · subst q
    rw [SimpleGraph.adj_comm,SimpleGraph.adj_comm (labelGraph _ _ _ _ _ _ _),labelGraph_root]
    exact terminal_spec I A S h hm e f 0 (.inl rfl) p
  rw [labelGraph_internal _ _ _ _ _ _ _ p q hp hq,splitName,splitName,
    splitGraph_internal _ _ _ _ _ ((pointName_injective I A h hm).ne hp)
      ((pointName_injective I A h hm).ne hq)]
  exact endpointGraph_adj I A S h hm p q

/-- The same vertex equivalence works for every pair of paid keys. -/
noncomputable def splitIso :
    labelGraph I A S h hm e f ≃g (splitGraph I A S e.val.1 f.val.1).induced where
  toEquiv := splitEquiv I A h hm
  map_rel_iff' := fun {p q} => splitGraph_adj I A S h hm e f p q

end MAP.Backend
