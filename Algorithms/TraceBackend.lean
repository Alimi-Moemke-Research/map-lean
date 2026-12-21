/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Incidence
public import PairTest
public import MAP.ContractEndpoint
public import MAP.SplitPath
import MAP.Expose
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-!
# Tracing the alternating path of a split graph

The first step follows the computed perfect matching from the extra
terminal. Each subsequent round emits a pair of the fixed matching
and follows the perfect matching to the next pair or the root.
The output lists only internal vertices, in order from terminal to root.

To bound intermediate encodings even on malformed inputs, a state is
a filtered list of declared names. Its first entry names the current
vertex. Each output pair can be computed independently by iterating
the transition up to its index.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Backend.Separator MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

abbrev PairTable := List (ℕ × ℕ)

/-- Both orientations of an edge are accepted. -/
def traceMates (vs : List ℕ) (m : PairTable) (x : ℕ) : List ℕ :=
  vs.filter fun y => decide ((x,y) ∈ m ∨ (y,x) ∈ m)

def traceMate (vs : List ℕ) (m : PairTable) (x : ℕ) : ℕ :=
  rowName (traceMates vs m x)

theorem traceMate_of_unique {vs : List ℕ} {m : PairTable} {x y : ℕ}
    (hy : y ∈ vs) (he : (x,y) ∈ m ∨ (y,x) ∈ m)
    (hu : ∀ z ∈ vs, (x,z) ∈ m ∨ (z,x) ∈ m → z = y) : traceMate vs m x = y := by
  have hm : y ∈ traceMates vs m x := List.mem_filter.mpr ⟨hy,decide_eq_true he⟩
  have hf : traceMate vs m x ∈ traceMates vs m x := by
    unfold traceMate
    cases h : traceMates vs m x with
    | nil => simp [h] at hm
    | cons => exact List.mem_cons_self
  exact hu _ (List.mem_filter.mp hf).1 (of_decide_eq_true (List.mem_filter.mp hf).2)

@[fun_prop] theorem traceMates_polytime :
    ComputableInPolyTime (fun x : (List ℕ × PairTable) × ℕ => traceMates x.1.1 x.1.2 x.2)
      (encProd (encProd encNames encEdgeList) encNat) encNames := by
  unfold traceMates
  apply ComputableInPolyTime.filterWithInput (encA := encNat) <;> fun_prop

@[fun_prop] theorem traceMate_polytime :
    ComputableInPolyTime (fun x : (List ℕ × PairTable) × ℕ => traceMate x.1.1 x.1.2 x.2)
      (encProd (encProd encNames encEdgeList) encNat) encNat :=
  rowName_polytime.comp traceMates_polytime

namespace Trace

/-- Vertex declarations, fixed matching, computed matching, terminal and root. -/
abbrev Data := ((List ℕ × PairTable) × PairTable) × (ℕ × ℕ)
abbrev encData := encProd (encProd (encProd encNames encEdgeList) encEdgeList)
  (encProd encNat encNat)

def start (d : Data) : List ℕ := traceMates d.1.1.1 d.1.2 d.2.1

def step (d : Data) (s : List ℕ) : List ℕ :=
  if rowName s = d.2.2 then s
  else traceMates d.1.1.1 d.1.2 (traceMate d.1.1.1 d.1.1.2 (rowName s))

def emit (d : Data) (s : List ℕ) : List ℕ :=
  if rowName s = d.2.2 then []
  else [rowName s,traceMate d.1.1.1 d.1.1.2 (rowName s)]

def run (d : Data) (s : List ℕ) (n : ℕ) : List ℕ :=
  (List.range n).flatMap fun i => emit d ((step d)^[i] s)

def output (d : Data) : List ℕ := run d (start d) d.1.1.1.length

theorem run_succ (d : Data) (s : List ℕ) (n : ℕ) :
    run d s (n+1) = emit d s ++ run d (step d s) n := by
  simp only [run,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map,
    Function.iterate_succ_apply,Function.iterate_zero_apply]

theorem run_stop (d : Data) (s : List ℕ) (n : ℕ) (h : rowName s = d.2.2) :
    run d s n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [run_succ,emit,step,h,ite_true,List.nil_append,ih]

theorem step_sublist (d : Data) (s : List ℕ) (h : s.Sublist d.1.1.1) :
    (step d s).Sublist d.1.1.1 := by
  unfold step
  split
  · exact h
  exact List.filter_sublist

@[fun_prop] theorem start_polytime : ComputableInPolyTime start encData encNames := by
  have h := ComputableInPolyTime.id' (encIn := encData)
  exact traceMates_polytime.comp ((h.fst'.fst'.fst'.prod h.fst'.snd').prod h.snd'.fst')

@[fun_prop] theorem step_polytime :
    ComputableInPolyTime (fun p : Data × List ℕ => step p.1 p.2)
      (encProd encData encNames) encNames := by
  have h := ComputableInPolyTime.fst encData encNames
  have hs := ComputableInPolyTime.snd encData encNames
  have hx := rowName_polytime.comp hs
  have hy := traceMate_polytime.comp (h.fst'.fst'.prod hx)
  have hz := traceMates_polytime.comp ((h.fst'.fst'.fst'.prod h.fst'.snd').prod hy)
  refine ((hx.beq h.snd'.snd').ite hs hz).of_enc_eq ?_
  intro x
  simp only [Function.comp_apply,beq_iff_eq,step]

@[fun_prop] theorem emit_polytime :
    ComputableInPolyTime (fun p : Data × List ℕ => emit p.1 p.2)
      (encProd encData encNames) encNames := by
  have h := ComputableInPolyTime.fst encData encNames
  have hx := rowName_polytime.comp (ComputableInPolyTime.snd encData encNames)
  have hy := traceMate_polytime.comp (h.fst'.fst'.prod hx)
  have nil := ComputableInPolyTime.const (encIn := encProd encData encNames)
    (encOut := encNames) []
  refine ((hx.beq h.snd'.snd').ite nil
    (ComputableInPolyTime.cons' hx (ComputableInPolyTime.cons' hy nil))).of_enc_eq ?_
  intro x
  simp only [Function.comp_apply,beq_iff_eq,emit]

theorem visit_polytime :
    ComputableInPolyTime (fun p : Data × ℕ => (step p.1)^[p.2] (start p.1))
      (encProd encData encUnary) encNames := by
  have h := ComputableInPolyTime.fst encData encUnary
  refine ComputableInPolyTime.iterateWith (par := Prod.fst) (count := Prod.snd)
    (init := fun p => start p.1) (step := step) h (ComputableInPolyTime.snd _ _)
    (start_polytime.comp h) step_polytime h.fst'.fst'.fst'.polyBounded_length ?_
  intro p i hi
  clear hi
  apply length_encList_sublist
  induction i with
  | zero => exact List.filter_sublist
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact step_sublist _ _ ih

@[fun_prop] theorem output_polytime : ComputableInPolyTime output encData encNames := by
  have hd := ComputableInPolyTime.fst encData encUnary
  have hv := (ComputableInPolyTime.id' (encIn := encData)).fst'.fst'.fst'
  exact ComputableInPolyTime.flatMapWithInput
    (f := fun d i => emit d ((step d)^[i] (start d)))
    (ComputableInPolyTime.range.comp ((ComputableInPolyTime.length encNat).comp hv))
    (emit_polytime.comp (hd.prod visit_polytime))

end Trace

/-- Internal vertices of the alternating path between two specified
names, given the two matchings. -/
def tracePairs (vs : List ℕ) (M P : PairTable) (t r : ℕ) : List ℕ :=
  Trace.output (((vs,M),P),t,r)

/-- Use the matching solver on the split graph. -/
def tracePath (H : Cslib.Complexity.Graph) (M : PairTable) (t r : ℕ) : List ℕ :=
  tracePairs H.vertices M H.maximumMatching t r

attribute [local fun_prop] Cslib.Complexity.Graph.computableInPolyTime_maximumMatching

@[fun_prop] theorem tracePath_polytime :
    ComputableInPolyTime (fun p : ((Cslib.Complexity.Graph × PairTable) × ℕ) × ℕ =>
      tracePath p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd (encProd encGraph encEdgeList) encNat) encNat) encNames := by
  unfold tracePath tracePairs
  fun_prop


/-! ## Agreement with an alternating path witness -/

variable {V : Type} {M N : Finset (Sym2 V)} {r x : V} {l : List V}

private theorem run_pairs (d : Trace.Data) (key : V ↪ ℕ) (hr : d.2.2 = key r)
    (hm : ∀ a b, s(a,b) ∈ M → traceMate d.1.1.1 d.1.1.2 (key a) = key b)
    (hn : ∀ a b, s(a,b) ∈ N → traceMate d.1.1.1 d.1.2 (key a) = key b)
    {L : List V} (hp : AlternatingPairs M N r L) (havoid : r ∉ L)
    (s : List ℕ) (hs : rowName s = rowName (L.map key)) (n : ℕ) (hlen : L.length ≤ n) :
    Trace.run d s n = L.map key := by
  have pair {s : List ℕ} {a b c : V} (h : rowName s = key a) (ha : r ≠ a)
      (hab : s(a,b) ∈ M) (hbc : s(b,c) ∈ N) :
      Trace.emit d s = [key a,key b] ∧ rowName (Trace.step d s) = key c := by
    have ne : rowName s ≠ d.2.2 := by rw [h,hr]; exact key.injective.ne ha.symm
    rw [Trace.emit,ite_eq_right ne,Trace.step,ite_eq_right ne,h,hm _ _ hab]
    exact ⟨rfl,hn _ _ hbc⟩
  induction hp generalizing s n with
  | @last a b hab hbr =>
    have ha : r ≠ a := fun e => havoid (List.mem_cons.mpr (.inl e))
    obtain ⟨he,hz⟩ := pair (s := s) hs ha hab hbr
    cases n with
    | zero => simp at hlen
    | succ n =>
      rw [Trace.run_succ,he,Trace.run_stop _ _ _ (hz.trans hr.symm)]
      rfl
  | @step a b c l hab hbc rest ih =>
    have ha : r ≠ a := fun e => havoid (List.mem_cons.mpr (.inl e))
    obtain ⟨he,hz⟩ := pair (s := s) hs ha hab hbc
    have htail : r ∉ c :: l :=
      fun h => havoid (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    cases n with
    | zero => simp at hlen
    | succ n =>
      rw [Trace.run_succ,he,ih htail _ hz n (by simp only [List.length_cons] at hlen ⊢; omega)]
      rfl

/-- It suffices to supply the mate equations along two represented
matchings. The order and multiplicity of vertex declarations are immaterial. -/
theorem tracePairs_eq (vs : List ℕ) (m p : PairTable) (t : ℕ) (key : V ↪ ℕ)
    (hm : ∀ a b, s(a,b) ∈ M → traceMate vs m (key a) = key b)
    (hn : ∀ a b, s(a,b) ∈ N → traceMate vs p (key a) = key b)
    (ht : traceMate vs p t = key x)
    (hp : AlternatingPairs M N r (x :: l)) (havoid : r ∉ x :: l)
    (hnd : (x :: l).Nodup) (hdecl : ∀ a, key a ∈ vs) :
    tracePairs vs m p t (key r) = (x :: l).map key := by
  have hsub : (x :: l).map key ⊆ vs := by
    intro i hi
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact hdecl a
  have hlen := (hnd.map key.injective).length_le_of_subset hsub
  rw [List.length_map] at hlen
  exact run_pairs (((vs,m),p),t,key r) key rfl hm hn hp havoid _ ht _ hlen


/-! ## The split graph -/

variable [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {J : SimpleGraph (Option V)} [DecidableRel J.Adj]
    {P : Finset (Sym2 (Option V))}
    (H : Cslib.Complexity.Graph) (key : Option V ≃ {i // i ∈ H.vertices}) (m : PairTable)

omit [DecidableEq V] in
private theorem traceMate_perfect (hp : IsEdgeMatching J P)
    (hP : ∀ a b, s(a,b) ∈ P ↔ ((key a).val,(key b).val) ∈ H.maximumMatching ∨
      ((key b).val,(key a).val) ∈ H.maximumMatching)
    (a b : Option V) (hab : s(a,b) ∈ P) :
    traceMate H.vertices H.maximumMatching (key a).val = (key b).val := by
  refine traceMate_of_unique (key b).property ((hP a b).mp hab) ?_
  intro z hz
  obtain ⟨c,hc⟩ := key.surjective ⟨z,hz⟩
  have he : z = (key c).val := congrArg Subtype.val hc.symm
  rw [he]
  intro hac
  exact congrArg (fun w => (key w).val) (edgeMatching_eq_of_mk_mem hp ((hP a c).mpr hac) hab)

omit [DecidableEq V] in
/-- Fixed matching tables may omit the extra terminal altogether. -/
theorem traceMate_fixed (hm : IsEdgeMatching G M)
    (hmiss : ∀ a, ((key (some a)).val,(key none).val) ∉ m ∧
      ((key none).val,(key (some a)).val) ∉ m)
    (hM : ∀ a b, s(a,b) ∈ M ↔
      ((key (some a)).val,(key (some b)).val) ∈ m ∨ ((key (some b)).val,(key (some a)).val) ∈ m)
    (a b : V) (hab : s(a,b) ∈ M) :
    traceMate H.vertices m (key (some a)).val = (key (some b)).val := by
  refine traceMate_of_unique (key (some b)).property ((hM a b).mp hab) ?_
  intro z hz
  obtain ⟨c,hc⟩ := key.surjective ⟨z,hz⟩
  have he : z = (key c).val := congrArg Subtype.val hc.symm
  rw [he]
  intro hac
  cases c with
  | none => exact False.elim (hac.elim (hmiss a).1 (hmiss a).2)
  | some c =>
    exact congrArg (fun w => (key (some w)).val)
      (edgeMatching_eq_of_mk_mem hm ((hM a c).mpr hac) hab)

/-- Retain the exact membership information in the returned matching
when restricting it to the old vertices of the split graph. -/
private theorem restrict_perfect (hproj : ∀ v w, J.Adj (some v) (some w) → G.Adj v w)
    (hp : IsEdgeMatching J P) (hfull : matchedFinset P = univ) :
    ∃ (x : V) (N : Finset (Sym2 V)), s(none,some x) ∈ P ∧ IsEdgeMatching G N ∧
      matchedFinset N = univ.erase x ∧
      ∀ a b, s(a,b) ∈ N ↔ s(some a,some b) ∈ P := by
  obtain ⟨z,_,hz⟩ := paired_of_covered hfull none (mem_univ _)
  have hadj : J.Adj none z := J.mem_edgeFinset.mp (hp.1 hz)
  cases z with
  | none => exact False.elim (hadj.ne rfl)
  | some x =>
    let f : V ↪ Option V := Function.Embedding.some
    let N := P.preimage f.sym2Map f.sym2Map.injective.injOn
    have mem (a b : V) : s(a,b) ∈ N ↔ s(some a,some b) ∈ P := mem_preimage
    have hsub : N.map f.sym2Map ⊆ P := by
      intro e he
      obtain ⟨d,hd,rfl⟩ := mem_map.mp he
      exact mem_preimage.mp hd
    have hn : IsEdgeMatching (J.comap some) N :=
      (matching_map_iff (G := J) (H := J.comap some) f (fun _ _ => Iff.rfl)).mp
        (edgeMatching_subset hp hsub)
    have hle : J.comap some ≤ G := fun v w hvw => hproj v w hvw
    refine ⟨x,N,hz,edge_matching_mono hle hn,?_,mem⟩
    ext v
    constructor
    · intro hv
      obtain ⟨w,_,hvw⟩ := paired_of_covered rfl v hv
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      rw [Sym2.eq_swap] at hz
      cases edgeMatching_eq_of_mk_mem hp hz ((mem v w).mp hvw)
    · intro hv
      obtain ⟨w,_,hvw⟩ := paired_of_covered hfull (some v) (mem_univ _)
      cases w with
      | none =>
        rw [Sym2.eq_swap] at hvw
        exact False.elim ((mem_erase.mp hv).1
          (Option.some.inj (edgeMatching_eq_of_mk_mem hp hvw hz)))
      | some w =>
        exact mem_filter.mpr ⟨mem_univ _,_,(mem v w).mpr hvw,Sym2.mem_mk_left ..⟩


/-- The list computed on the split graph realizes a simple alternating
path. The first and last steps use the respective split incidences. -/
theorem tracePath_spec (hm : IsEdgeMatching G M) (hcov : matchedFinset M = univ.erase r)
    (hroot : ¬ J.Adj none (some r))
    (hproj : ∀ a b, J.Adj (some a) (some b) → G.Adj a b)
    (hp : IsEdgeMatching J P) (hfull : matchedFinset P = univ)
    (hP : ∀ a b, s(a,b) ∈ P ↔ ((key a).val,(key b).val) ∈ H.maximumMatching ∨
      ((key b).val,(key a).val) ∈ H.maximumMatching)
    (hM : ∀ a b, s(a,b) ∈ M → traceMate H.vertices m (key (some a)).val = (key (some b)).val) :
    ∃ (x : V) (l : List V) (N : Finset (Sym2 V)), J.Adj none (some x) ∧
      (x :: l).Nodup ∧ r ∉ x :: l ∧ IsEdgeMatching G N ∧
      AlternatingPairs M N r (x :: l) ∧
      J.Adj (some ((x :: l).getLast (List.cons_ne_nil _ _))) (some r) ∧
      tracePath H m (key none).val (key (some r)).val =
        (x :: l).map (fun i => (key (some i)).val) := by
  obtain ⟨x,N,hx,hn,hN,hback⟩ := restrict_perfect hproj hp hfull
  have hadj : J.Adj none (some x) := J.mem_edgeFinset.mp (hp.1 hx)
  have hxU : x ∈ univ.erase r := mem_erase.mpr ⟨fun h => hroot (h ▸ hadj),mem_univ _⟩
  have hmiss (w : V) (_ : w ∈ univ.erase r) (hxw : s(x,w) ∈ N) : False := by
    have h : x ∈ matchedFinset N :=
      mem_filter.mpr ⟨mem_univ _,_,hxw,Sym2.mem_mk_left ..⟩
    rw [hN] at h
    exact notMem_erase _ _ h
  have hcover (v : V) (_ : v ∈ univ.erase r) (hvx : v ≠ x) :
      ∃ w ∈ univ.erase r ∪ {r}, s(v,w) ∈ N := by
    obtain ⟨w,_,hvw⟩ := paired_of_covered hN v (mem_erase.mpr ⟨hvx,mem_univ _⟩)
    exact ⟨w,by by_cases hw : w = r <;> simp [hw],hvw⟩
  obtain ⟨b,hb,l,hnd,hsub,hpath⟩ :=
    trace_alternating_pairs hm hn (paired_of_covered hcov) hxU hmiss hcover
  have hbr := mem_singleton.mp hb
  subst b
  have hr : r ∉ x :: l := fun h => notMem_erase _ _ (hsub (List.mem_toFinset.mpr h))
  have hmate := traceMate_perfect H key hp hP
  let name : V ↪ ℕ := ⟨fun i => (key (some i)).val,
    fun _ _ he => Option.some.inj (key.injective (Subtype.ext he))⟩
  refine ⟨x,l,N,hadj,hnd,hr,hn,hpath,?_,?_⟩
  · exact J.mem_edgeFinset.mp (hp.1 ((hback _ _).mp (hpath.last_mem _)))
  exact tracePairs_eq H.vertices m H.maximumMatching _ name hM
    (fun a b hab => hmate _ _ ((hback a b).mp hab)) (hmate _ _ hx)
    hpath hr hnd (fun a => (key (some a)).property)


/-! ## The two prescribed paid labels -/

open MAP.Endpoint

variable (I : Input) (A S : List ℕ)

/-- Apply the same doubling as in the split graph. -/
def splitPairs : PairTable := (endpointPairs I A).map (fun e => (e.1 + e.1,e.2 + e.2))

/-- The extra terminal has name one. Undo the doubling of all internal
vertices to return the names in the original endpoint graph. -/
def contactPath (e f : ℕ) : List ℕ :=
  (tracePath (splitGraph I A S e f) (splitPairs I A) 1 0).map (fun i => i >>> 1)

@[fun_prop] theorem splitPairs_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ => splitPairs x.1 x.2)
      (encProd encInput encNames) encEdgeList := by
  unfold splitPairs
  fun_prop

@[fun_prop] theorem contactPath_polytime :
    ComputableInPolyTime (fun x : SplitInput => contactPath x.1.1.1 x.1.1.2 x.1.2 x.2.1 x.2.2)
      encSplitInput encNames := by
  have hp := ComputableInPolyTime.fst encEndpointInput (encProd encNat encNat)
  have hm := splitPairs_polytime.comp hp.fst'
  have h := tracePath_polytime.comp (((splitGraph_polytime.prod hm).prod
    (ComputableInPolyTime.const 1)).prod (ComputableInPolyTime.const 0))
  exact (ComputableInPolyTime.map (ComputableInPolyTime.binary_shiftRight'
    (ComputableInPolyTime.id' (encIn := encNat)) (ComputableInPolyTime.const 1))).comp h

private theorem mem_splitPairs (i j : ℕ) :
    (i + i,j + j) ∈ splitPairs I A ↔ (i,j) ∈ endpointPairs I A := by
  rw [splitPairs,List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,h,e⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    dsimp only at h₁ h₂
    exact (show (a,b) = (i,j) from Prod.ext (by omega) (by omega)) ▸ h
  · exact fun h => ⟨(i,j),h,rfl⟩

private theorem splitPairs_miss (i : ℕ) :
    (i,1) ∉ splitPairs I A ∧ (1,i) ∉ splitPairs I A := by
  constructor <;> intro he <;> obtain ⟨⟨x,y⟩,_,h⟩ := List.mem_map.mp he <;>
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h <;> dsimp only at h₁ h₂ <;> omega

set_option synthInstance.maxSize 512

variable (h : Valid I) (hm : (network I h).FreeMatching)

include hm in
theorem splitPairs_iff (a b : EndpointPoint I A h) :
    s(a,b) ∈ matching (network I h) (decodeBlocks I A h) ↔
      (splitName I A h (some a),splitName I A h (some b)) ∈ splitPairs I A ∨
      (splitName I A h (some b),splitName I A h (some a)) ∈ splitPairs I A := by
  rw [splitName,splitName,mem_splitPairs,mem_splitPairs,
    mem_endpointPairs I A h hm,mem_endpointPairs I A h hm]
  constructor
  · intro he
    obtain ⟨c,_,hc⟩ := mem_image.mp he
    rcases Sym2.eq_iff.mp hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨c,rfl,rfl⟩
    · exact .inr ⟨c,rfl,rfl⟩
  · rintro (⟨c,rfl,rfl⟩ | ⟨c,rfl,rfl⟩)
    · exact pair_mem _ _ _
    · rw [Sym2.eq_swap]
      exact pair_mem _ _ _


variable (e f : Entry I.2.2)

/-- A successful test yields an explicit path through the original
endpoint names, with both paid contacts in the prescribed order. -/
theorem contactPath_spec (ht : pairTest I A S e.val.1 f.val.1 = true) :
    ∃ (x : EndpointPoint I A h) (l : List (EndpointPoint I A h))
      (N : Finset (Sym2 (EndpointPoint I A h))),
      (x :: l).Nodup ∧ none ∉ x :: l ∧
      IsEdgeMatching (graph (network I h) (decodeBlocks I A h) hm
        (rowOrientation I h hm) (selection I.2.1 S)) N ∧
      AlternatingPairs (matching (network I h) (decodeBlocks I A h)) N none (x :: l) ∧
      Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S) none x e ∧
      Link (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S) ((x :: l).getLast (List.cons_ne_nil _ _)) none f ∧
      contactPath I A S e.val.1 f.val.1 = (x :: l).map (pointName I A h) := by
  obtain ⟨P,hp,hfull,hP⟩ := pairTest_matching I A S h hm e f ht
  have hM := matching_ok (network I h) (decodeBlocks I A h) hm
    (rowOrientation I h hm) (selection I.2.1 S)
  let K := splitGraph I A S e.val.1 f.val.1
  let k := splitEquiv I A h hm
  have hmate := traceMate_fixed K k (splitPairs I A) hM
    (fun a => splitPairs_miss I A _) (splitPairs_iff I A h hm)
  obtain ⟨x,l,N,hx,hnd,hr,hn,hpath,hz,htrace⟩ := tracePath_spec K k (splitPairs I A)
    hM (matching_coverage _ _) (labelGraph_no_root I A S h hm e f)
    (labelGraph_project I A S h hm e f) hp hfull hP hmate
  refine ⟨x,l,N,hnd,hr,hn,hpath,(labelGraph_new I A S h hm e f x).mp hx,
    ((labelGraph_root I A S h hm e f _).mp hz.symm).symm,?_⟩
  change (tracePath K (splitPairs I A) (k none).val (k (some none)).val).map
    (fun i => i >>> 1) = _
  refine (congrArg (List.map (fun i : ℕ => i >>> 1)) htrace).trans ?_
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  change (pointName I A h i + pointName I A h i) >>> 1 = _
  rw [Nat.shiftRight_eq_div_pow]
  omega


/-- The computed name list traverses whole free pairs and has a
realization by distinct original labels. -/
theorem contactPath_realized (ht : pairTest I A S e.val.1 f.val.1 = true) :
    ∃ (L : List (Inactive (network I h) (decodeBlocks I A h) × Bool))
      (es : List (Entry I.2.2)),
      contactPath I A S e.val.1 f.val.1 =
        (pairPath (network I h) (decodeBlocks I A h) L).map (pointName I A h) ∧
      L ≠ [] ∧ (L.map Prod.fst).Nodup ∧
      Realized (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm)
        (selection I.2.1 S) none L (e :: (es ++ [f])) ∧ (e :: (es ++ [f])).Nodup := by
  obtain ⟨x,l,N,hnd,_,hn,hpath,hx,hz,he⟩ := contactPath_spec I A S h hm e f ht
  obtain ⟨L,es,hl,hr⟩ := realize_path hpath hn hnd (List.cons_ne_nil _ _) hx hz
    (pairTest_distinct I A S e f ht)
  exact ⟨L,es,he.trans (congrArg (List.map (pointName I A h)) hl),hr⟩

end MAP.Backend
