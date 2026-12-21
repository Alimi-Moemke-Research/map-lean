/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Components
public import MAP.Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Testing four units of capacity on every nontrivial cut

An edge of capacity m is listed m times. Test preconnectedness before
and after deleting up to three list positions. Positions distinguish
parallel copies of the same edge. An empty vertex list passes, since
there are no nontrivial cuts.
-/

@[expose] public section
namespace MAP.Backend

open Finset Cslib.WeightedCut
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

/-- Count every listed occurrence whose endpoints lie on opposite sides. -/
def rawCap (vs : List ℕ) (es : List (ℕ × ℕ)) (T : Finset {v // v ∈ vs}) : ℕ :=
  es.countP fun e => decide (¬ (e.1 ∈ T.image Subtype.val ↔ e.2 ∈ T.image Subtype.val))

namespace FourCut

def preconnected (G : Cslib.Complexity.Graph) : Bool :=
  G.vertices.all fun v =>
    G.vertices.all fun u => decide (u ∈ componentFrom G G.vertices v)

def omitEdge (G : Cslib.Complexity.Graph) (i : ℕ) : Cslib.Complexity.Graph :=
  ⟨G.vertices,G.edges.take i ++ G.edges.drop (i+1)⟩

/-- Test preconnectedness after all sequences of at most d deletions. -/
def survives : ℕ → Cslib.Complexity.Graph → Bool
  | 0, G => preconnected G
  | d+1, G => preconnected G &&
      (List.range G.edges.length).all (fun i => survives d (omitEdge G i))

private theorem reachable_iff (G : Cslib.Complexity.Graph) (v u : {i // i ∈ G.vertices}) :
    u.val ∈ componentFrom G G.vertices v.val ↔ G.induced.Reachable v u := by
  let S := decodeNames G G.vertices
  have hall (x : {i // i ∈ G.vertices}) : x ∈ S := (mem_decodeNames G _).mpr x.property
  let inc : G.induced →g G.induced.induce (S : Set {i // i ∈ G.vertices}) :=
    { toFun := fun x => ⟨x,hall x⟩, map_rel' := fun h => h }
  let out : G.induced.induce (S : Set {i // i ∈ G.vertices}) →g G.induced :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  rw [← mem_decodeNames _ _ (u := u),componentFrom_spec _ _ v (hall v),
    mem_iterInducedNbh_iff_reachable _ _ (hall v) (hall u)]
  exact ⟨fun h => h.map out,fun h => h.map inc⟩

theorem preconnected_iff (G : Cslib.Complexity.Graph) :
    preconnected G = true ↔ G.induced.Preconnected := by
  simp only [preconnected,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h v u => (reachable_iff G v u).mp (h v.val v.property u.val u.property),
    fun h v hv u hu => (reachable_iff G ⟨v,hv⟩ ⟨u,hu⟩).mpr (h _ _)⟩

private theorem cut_criterion {V : Type} [Fintype V] [DecidableEq V] (J : SimpleGraph V) :
    J.Preconnected ↔
      ∀ T : Finset V, IsNonTrivialCut T → ∃ a ∈ T, ∃ b ∉ T, J.Adj a b := by
  classical
  constructor
  · intro hc T hT
    by_contra hn
    have close {a b} (he : J.Adj a b) (ha : a ∈ T) : b ∈ T := by
      by_contra hb
      exact hn ⟨a,ha,b,hb,he⟩
    have path {a b} (p : J.Walk a b) : a ∈ T → b ∈ T := by
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (close h ha)
    obtain ⟨a,ha⟩ := hT.1
    exact hT.2 (eq_univ_of_forall (fun b => (hc a b).elim (fun p => path p ha)))
  · intro hc v u
    by_contra hn
    let T := univ.filter (J.Reachable v)
    have mem (a) : a ∈ T ↔ J.Reachable v a := by simp [T]
    have hT : IsNonTrivialCut T := ⟨⟨v,(mem v).mpr .rfl⟩,fun h =>
      hn ((mem u).mp (h.symm ▸ mem_univ u))⟩
    obtain ⟨a,ha,b,hb,he⟩ := hc T hT
    exact hb ((mem b).mpr (((mem a).mp ha).trans he.reachable))

variable (vs : List ℕ) (es : List (ℕ × ℕ))

private theorem val_mem (T : Finset {v // v ∈ vs}) (v : {v // v ∈ vs}) :
    v.val ∈ T.image Subtype.val ↔ v ∈ T := by
  rw [mem_image]
  exact ⟨fun ⟨a,ha,h⟩ => Subtype.ext h ▸ ha,fun h => ⟨v,h,rfl⟩⟩

private theorem raw_positive (hv : ∀ a ∈ es, a.1 ∈ vs ∧ a.2 ∈ vs)
    (T : Finset {v // v ∈ vs}) :
    0 < rawCap vs es T ↔ ∃ a ∈ T, ∃ b ∉ T, (Cslib.Complexity.Graph.mk vs es).induced.Adj a b := by
  rw [rawCap,List.countP_pos_iff]
  constructor
  · rintro ⟨e,he,hcross⟩
    let x : {v // v ∈ vs} := ⟨e.1,(hv e he).1⟩
    let y : {v // v ∈ vs} := ⟨e.2,(hv e he).2⟩
    have hn : ¬ (x ∈ T ↔ y ∈ T) := by
      rw [← val_mem vs T x,← val_mem vs T y]
      exact of_decide_eq_true hcross
    have hne : x.val ≠ y.val := fun h => hn (by rw [show x = y from Subtype.ext h])
    have hadj : (Cslib.Complexity.Graph.mk vs es).induced.Adj x y :=
      Graph.toSimpleGraph_adj.mpr ⟨hne,.inl he⟩
    by_cases hx : x ∈ T
    · exact ⟨x,hx,y,fun hy => hn (iff_of_true hx hy),hadj⟩
    · exact ⟨y,by by_contra hy; exact hn (iff_of_false hx hy),x,hx,hadj.symm⟩
  · rintro ⟨x,hx,y,hy,he⟩
    rcases (Graph.toSimpleGraph_adj.mp ((Graph.induced_adj).mp he)).2 with h | h
    · exact ⟨_,h,decide_eq_true (fun hn => hy ((val_mem vs T y).mp
        (hn.mp ((val_mem vs T x).mpr hx))))⟩
    · exact ⟨_,h,decide_eq_true (fun hn => hy ((val_mem vs T y).mp
        (hn.mpr ((val_mem vs T x).mpr hx))))⟩

theorem preconnected_spec (hv : ∀ a ∈ es, a.1 ∈ vs ∧ a.2 ∈ vs) :
    preconnected ⟨vs,es⟩ = true ↔
      ∀ T : Finset {v // v ∈ vs}, IsNonTrivialCut T → 0 < rawCap vs es T := by
  rw [preconnected_iff,cut_criterion]
  exact forall_congr' fun T => imp_congr_right fun _ => (raw_positive vs es hv T).symm

private theorem count_remove {α : Type} (p : α → Bool) (L : List α) {i : ℕ}
    (hi : i < L.length) :
    L.countP p = (L.take i ++ L.drop (i+1)).countP p + (if p L[i] then 1 else 0) := by
  have he := List.take_append_drop i L
  rw [List.drop_eq_getElem_cons hi] at he
  have hc := congrArg (List.countP p) he
  rw [List.countP_append,List.countP_cons] at hc
  rw [List.countP_append]
  omega

private theorem count_succ_iff {α : Type} (p : α → Bool) (L : List α) (d : ℕ) :
    (0 < L.countP p ∧ ∀ i < L.length, d+1 ≤ (L.take i ++ L.drop (i+1)).countP p) ↔
      d+1+1 ≤ L.countP p := by
  constructor
  · rintro ⟨hpos,ht⟩
    obtain ⟨a,ha,hpa⟩ := List.countP_pos_iff.mp hpos
    obtain ⟨i,hi,hie⟩ := List.mem_iff_getElem.mp ha
    have hc := count_remove p L hi
    rw [hie,hpa,ite_eq_left rfl] at hc
    have := ht i hi
    omega
  · intro h
    refine ⟨by omega,fun i hi => ?_⟩
    have hc := count_remove p L hi
    split at hc <;> omega

private theorem raw_step (T : Finset {v // v ∈ vs}) (d : ℕ) :
    (0 < rawCap vs es T ∧ ∀ i < es.length, d+1 ≤ rawCap vs (es.take i ++ es.drop (i+1)) T) ↔
      d+1+1 ≤ rawCap vs es T :=
  count_succ_iff _ _ _

theorem survives_spec (d : ℕ) (hv : ∀ a ∈ es, a.1 ∈ vs ∧ a.2 ∈ vs) :
    survives d ⟨vs,es⟩ = true ↔
      ∀ T : Finset {v // v ∈ vs}, IsNonTrivialCut T → d+1 ≤ rawCap vs es T := by
  induction d generalizing es with
  | zero => exact preconnected_spec vs es hv
  | succ d ih =>
    have hvs (i : ℕ) : ∀ a ∈ es.take i ++ es.drop (i+1), a.1 ∈ vs ∧ a.2 ∈ vs := by
      intro a ha
      apply hv
      rcases List.mem_append.mp ha with h | h
      · exact List.take_subset _ _ h
      · exact List.drop_subset _ _ h
    rw [survives,Bool.and_eq_true,preconnected_spec vs es hv,List.all_eq_true]
    change (_ ∧ ∀ i ∈ List.range es.length,
      survives d ⟨vs,es.take i ++ es.drop (i+1)⟩ = true) ↔ _
    simp only [List.mem_range]
    constructor
    · rintro ⟨hpos,hd⟩ T hT
      apply (raw_step vs es T d).mp
      exact ⟨hpos T hT,fun i hi => (ih _ (hvs i)).mp (hd i hi) T hT⟩
    · intro h
      refine ⟨fun T hT => ?_,fun i hi => (ih _ (hvs i)).mpr ?_⟩
      · exact ((raw_step vs es T d).mpr (h T hT)).1
      · intro T hT
        exact ((raw_step vs es T d).mpr (h T hT)).2 i hi

theorem preconnected_polytime : ComputableInPolyTime preconnected encGraph encBool := by
  have hp := ComputableInPolyTime.fst (encProd encGraph encNat) encNat
  have hc := componentFrom_polytime.comp
    ((hp.fst'.prod (encGraph_vertices_polyTime hp.fst')).prod hp.snd')
  have htest := ComputableInPolyTime.decide_mem hc
    (ComputableInPolyTime.snd (encProd encGraph encNat) encNat)
  have hv := encGraph_vertices_polyTime (ComputableInPolyTime.id' (encIn := encGraph))
  have ht := ComputableInPolyTime.allWith htest ComputableInPolyTime.id'
    (encGraph_vertices_polyTime (ComputableInPolyTime.fst encGraph encNat))
  exact ComputableInPolyTime.allWith ht ComputableInPolyTime.id' hv

theorem omitEdge_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => omitEdge x.1 x.2)
      (encProd encGraph encUnary) encGraph := by
  have hg := ComputableInPolyTime.fst encGraph encUnary
  have hi := ComputableInPolyTime.snd encGraph encUnary
  have he := encGraph_edges_polyTime hg
  exact encGraph_mk_polyTime (encGraph_vertices_polyTime hg)
    ((ComputableInPolyTime.listAppend (encProd encNat encNat)).comp
      ((ComputableInPolyTime.listTakeWithInput he hi).prod
        (ComputableInPolyTime.listDropWithInput he (ComputableInPolyTime.unary_succ.comp hi))))

theorem survives_polytime (d : ℕ) : ComputableInPolyTime (survives d) encGraph encBool := by
  induction d with
  | zero => exact preconnected_polytime
  | succ d ih =>
    have hg := ComputableInPolyTime.id' (encIn := encGraph)
    have hr := ComputableInPolyTime.range.comp
      ((ComputableInPolyTime.length (encProd encNat encNat)).comp (encGraph_edges_polyTime hg))
    have hall := ComputableInPolyTime.allWith (ih.comp omitEdge_polytime) hg hr
    exact ComputableInPolyTime.bool_and' preconnected_polytime hall

end FourCut

/-- Preconnectedness under all deletions of at most three edge occurrences. -/
def fourCut := FourCut.survives 3

@[fun_prop] theorem fourCut_polytime : ComputableInPolyTime fourCut encGraph encBool :=
  FourCut.survives_polytime 3

theorem fourCut_spec (vs : List ℕ) (es : List (ℕ × ℕ))
    (hv : ∀ a ∈ es, a.1 ∈ vs ∧ a.2 ∈ vs) :
    fourCut ⟨vs,es⟩ = true ↔
      ∀ T : Finset {v // v ∈ vs}, IsNonTrivialCut T → 4 ≤ rawCap vs es T :=
  FourCut.survives_spec vs es 3 hv

end MAP.Backend
