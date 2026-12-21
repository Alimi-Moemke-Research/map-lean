/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Components
public import MAP.LiftGraph
public import MAP.Recursion
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-!
# Contraction on encoded graphs

For a declared representative in the contracted set, keep its original
name and all names outside the set. Reject edges with undeclared endpoints
before projection so that a malformed input edge cannot become valid by
contraction. Delete loops and keep parallel copies in their original order.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Mass
open Cslib.Complexity Turing.MultiTapeTM

/-- Project a name inside X to its representative. -/
def contractName (X : List ℕ) (r v : ℕ) : ℕ := if v ∈ X then r else v

variable (G : Cslib.Complexity.Graph) (X : List ℕ)

/-- Keeping only declared endpoints both before and after projection
also bounds the output for malformed representative names. -/
def contract (r : ℕ) : Cslib.Complexity.Graph :=
  let vs := G.vertices.filter fun v => decide (v = r ∨ v ∉ X)
  let es := G.edges.filter fun e => decide (e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices)
  let ps := es.map fun e => (contractName X r e.1, contractName X r e.2)
  ⟨vs, ps.filter fun e => decide (e.1 ≠ e.2 ∧ e.1 ∈ vs ∧ e.2 ∈ vs)⟩

section Encoding

variable (r : ℕ)

theorem mem_contract_vertices {v : ℕ} :
    v ∈ (contract G X r).vertices ↔ v ∈ G.vertices ∧ (v = r ∨ v ∉ X) := by
  simp [contract]

theorem contract_vertices_sublist : (contract G X r).vertices.Sublist G.vertices :=
  List.filter_sublist

theorem contract_edges_length : (contract G X r).edges.length ≤ G.edges.length := by
  unfold contract
  dsimp only
  apply (List.length_filter_le _ _).trans
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem contract_edges_declared {e : ℕ × ℕ} (he : e ∈ (contract G X r).edges) :
    e.1 ≠ e.2 ∧ e.1 ∈ (contract G X r).vertices ∧ e.2 ∈ (contract G X r).vertices :=
  of_decide_eq_true (List.mem_filter.mp he).2

theorem mem_contract_edges {a b : {v // v ∈ (contract G X r).vertices}} (hab : a ≠ b) :
    (a.val,b.val) ∈ (contract G X r).edges ↔
      ∃ x y : {v // v ∈ G.vertices}, (x.val,y.val) ∈ G.edges ∧
        contractName X r x.val = a.val ∧ contractName X r y.val = b.val := by
  simp only [contract, List.mem_filter, decide_eq_true_eq]
  have h : a.val ≠ b.val := fun he => hab (Subtype.ext he)
  rw [and_iff_left ⟨h,(mem_contract_vertices G X r).mp a.property,
    (mem_contract_vertices G X r).mp b.property⟩, List.mem_map]
  constructor
  · rintro ⟨⟨x,y⟩,he,hp⟩
    obtain ⟨hxy,hm⟩ := List.mem_filter.mp he
    obtain ⟨hx,hy⟩ := of_decide_eq_true hm
    exact ⟨⟨x,hx⟩,⟨y,hy⟩,hxy,Prod.mk.inj hp⟩
  · rintro ⟨x,y,hxy,hx,hy⟩
    exact ⟨(x.val,y.val),List.mem_filter.mpr ⟨hxy,decide_eq_true ⟨x.property,y.property⟩⟩,
      Prod.ext hx hy⟩

/-- Adjacency of the encoded graph is witnessed by an original edge
in the required orientation. -/
theorem contract_adj (a b : {v // v ∈ (contract G X r).vertices}) :
    (contract G X r).induced.Adj a b ↔ a ≠ b ∧
      ∃ x y : {v // v ∈ G.vertices}, G.induced.Adj x y ∧
        contractName X r x.val = a.val ∧ contractName X r y.val = b.val := by
  rw [Graph.induced_adj, Graph.toSimpleGraph_adj, Ne, Subtype.val_inj]
  refine and_congr_right fun hab => ?_
  rw [mem_contract_edges G X r hab, mem_contract_edges G X r (Ne.symm hab)]
  constructor
  · rintro (⟨x,y,he,hx,hy⟩|⟨x,y,he,hx,hy⟩)
    · refine ⟨x,y,(Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨?_,.inl he⟩,hx,hy⟩
      intro h
      rw [h] at hx
      exact hab (Subtype.ext (hx.symm.trans hy))
    · refine ⟨y,x,(Graph.induced_adj.trans Graph.toSimpleGraph_adj).mpr ⟨?_,.inr he⟩,hy,hx⟩
      intro h
      rw [h] at hy
      exact hab (Subtype.ext (hy.symm.trans hx))
  · rintro ⟨x,y,he,hx,hy⟩
    rcases ((Graph.induced_adj.trans Graph.toSimpleGraph_adj).mp he).2 with hm|hm
    · exact .inl ⟨x,y,hm,hx,hy⟩
    · exact .inr ⟨y,x,hm,hy,hx⟩

end Encoding

section Correctness

variable (r : {v // v ∈ G.vertices})

/-- The extra quotient vertex receives the name of the representative. -/
def quotientVertex : MAP.Mass.Quotient (decodeNames G X) →
    {v // v ∈ (contract G X r).vertices}
  | none => ⟨r.val,(mem_contract_vertices G X r).mpr ⟨r.property,.inl rfl⟩⟩
  | some v => ⟨v.val.val,(mem_contract_vertices G X r).mpr
      ⟨v.val.property,.inr fun h => v.property ((mem_decodeNames G X).mpr h)⟩⟩

theorem quotientVertex_collapse (v : {j // j ∈ G.vertices}) :
    (quotientVertex G X r (collapse (decodeNames G X) v)).val = contractName X r v.val := by
  by_cases hv : v ∈ decodeNames G X
  · simp [collapse,hv,quotientVertex,contractName,(mem_decodeNames G X).mp hv]
  · have hn := mt (mem_decodeNames G X).mpr hv
    simp [collapse,hv,quotientVertex,contractName,hn]

/-- Identify the abstract quotient with the declared vertices of the output. -/
def contractEquiv (hr : r.val ∈ X) :
    MAP.Mass.Quotient (decodeNames G X) ≃ {v // v ∈ (contract G X r).vertices} where
  toFun := quotientVertex G X r
  invFun v := collapse (decodeNames G X)
    ⟨v.val,(contract_vertices_sublist G X r).subset v.property⟩
  left_inv := by
    rintro (_|⟨v,hv⟩)
    · exact MAP.Lift.collapse_eq_none.mpr ((mem_decodeNames G X).mpr hr)
    · exact MAP.Lift.collapse_eq_some.mpr rfl
  right_inv := by
    intro v
    apply Subtype.ext
    rw [quotientVertex_collapse,contractName]
    rcases ((mem_contract_vertices G X r).mp v.property).2 with hv|hv
    · simp [hv]
    · simp [hv]

/-- The computed graph and the abstract contraction have the same edges
under the naming convention of the algorithm. -/
def contractIso (hr : r.val ∈ X) :
    contractGraph G.induced (decodeNames G X) ≃g (contract G X r).induced where
  toEquiv := contractEquiv G X r hr
  map_rel_iff' := by
    intro a b
    let e := contractEquiv G X r hr
    have hp (x : {v // v ∈ G.vertices}) :
        (e (collapse (decodeNames G X) x)).val = contractName X r x.val :=
      quotientVertex_collapse G X r x
    change (contract G X r).induced.Adj (e a) (e b) ↔ _
    rw [contract_adj]
    constructor
    · rintro ⟨hne,x,y,hxy,hx,hy⟩
      have ha := e.injective (Subtype.ext ((hp x).trans hx))
      have hb := e.injective (Subtype.ext ((hp y).trans hy))
      rw [← ha, ← hb] at hne ⊢
      exact MAP.Twins.adj_collapse _ hxy (fun h => hne (congrArg e h))
    · intro hab
      obtain ⟨x,y,hx,hy,hxy⟩ := MAP.Lift.quotient_witness G.induced hab
      refine ⟨e.injective.ne hab.ne,x,y,hxy,?_,?_⟩
      · rw [← hx, hp]
      · rw [← hy, hp]

variable (hr : r.val ∈ X)
include hr

@[simp] theorem contractIso_none : (contractIso G X r hr none).val = r.val := rfl

@[simp] theorem contractIso_some (u : {v // v ∉ decodeNames G X}) :
    (contractIso G X r hr (some u)).val = u.val.val := rfl

theorem contractIso_symm_apply (u : {v // v ∈ (contract G X r).vertices}) :
    (contractIso G X r hr).symm u = collapse (decodeNames G X)
      ⟨u.val,(contract_vertices_sublist G X r).subset u.property⟩ := rfl

theorem contractIso_collapse (v : {j // j ∈ G.vertices}) :
    (contractIso G X r hr (collapse (decodeNames G X) v)).val = contractName X r v.val :=
  quotientVertex_collapse G X r v

theorem contract_connected (hc : G.induced.Connected) :
    (contract G X r).induced.Connected :=
  (contractIso G X r hr).connected_iff.mp
    (MAP.Twins.connected_collapse hc ⟨r,(mem_decodeNames G X).mpr hr⟩)

theorem contract_card :
    Fintype.card {v // v ∈ (contract G X r).vertices} + (decodeNames G X).card =
      Fintype.card {v // v ∈ G.vertices} + 1 := by
  rw [← Fintype.card_congr (contractEquiv G X r hr)]
  exact card_quotient _

theorem contract_distinct_length :
    (contract G X r).distinctVertices.length + (decodeNames G X).card =
      G.distinctVertices.length + 1 := by
  rw [Graph.length_distinctVertices, Graph.length_distinctVertices,
    ← Graph.card_vertexSubtype, ← Graph.card_vertexSubtype]
  exact contract_card G X r hr

theorem contract_decrease (hX : 2 ≤ (decodeNames G X).card) :
    (contract G X r).distinctVertices.length < G.distinctVertices.length := by
  have := contract_distinct_length G X r hr
  omega

end Correctness

/-! ## A common quadratic bound for repeated contractions -/

/-- A smaller graph lists a sublist of the original names and at most
as many edges. Each edge either appears in the input or has endpoints
among the original names. The first alternative allows malformed input. -/
structure ContractionBound (G H : Cslib.Complexity.Graph) : Prop where
  vertices : H.vertices.Sublist G.vertices
  edges : H.edges.length ≤ G.edges.length
  names : ∀ e ∈ H.edges, e ∈ G.edges ∨ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices

theorem contractionBound_contract (r : ℕ) : ContractionBound G (contract G X r) := by
  have hv := contract_vertices_sublist G X r
  refine ⟨hv,contract_edges_length G X r,?_⟩
  intro e he
  obtain ⟨_,ha,hb⟩ := contract_edges_declared G X r he
  exact .inr ⟨hv.subset ha,hv.subset hb⟩

/-- The vertex list needs at most n bits. Each of at most n edges
uses a pair of labels of at most n bits each, plus framing. -/
def contractionEnvelope (n : ℕ) : ℕ := n + n * (2 * (2 * n + 1 + n) + 1)

theorem contractionEnvelope_polyBounded {α : Type*} {size : α → ℕ} :
    PolyBounded size (fun x => contractionEnvelope (size x)) :=
  .add .self (.mul .self (.add (.mul (.const 2)
    (.add (.add (.mul (.const 2) .self) (.const 1)) .self)) (.const 1)))

private theorem graph_length (H : Cslib.Complexity.Graph) :
    (encGraph H).length =
      2 * (encList encNat H.vertices).length + 1 + (encEdgeList H.edges).length := by
  rw [encGraph_apply, encGraphFields, length_encProd]

private theorem element_length {α : Type} (enc : α ↪ List Bool)
    {l : List α} {x : α} (hx : x ∈ l) : (enc x).length ≤ (encList enc l).length := by
  have h := length_encList_sublist enc (List.singleton_sublist.mpr hx)
  rw [encList_cons, List.length_append, length_delimit] at h
  omega

namespace ContractionBound

theorem refl : ContractionBound G G := ⟨.refl _, le_rfl, fun _ h => .inl h⟩

variable {G H J : Cslib.Complexity.Graph}

theorem trans (h : ContractionBound G H) (h' : ContractionBound H J) :
    ContractionBound G J := by
  refine ⟨h'.vertices.trans h.vertices,h'.edges.trans h.edges,?_⟩
  intro e he
  rcases h'.names e he with he'|⟨ha,hb⟩
  · exact h.names e he'
  · exact .inr ⟨h.vertices.subset ha,h.vertices.subset hb⟩

theorem length (h : ContractionBound G H) :
    (encGraph H).length ≤ contractionEnvelope (encGraph G).length := by
  let n := (encGraph G).length
  have hG : 2 * (encList encNat G.vertices).length + 1 + (encEdgeList G.edges).length = n :=
    (graph_length G).symm
  have hv {x : ℕ} (hx : x ∈ G.vertices) : (encNat x).length ≤ n :=
    (element_length encNat hx).trans (by omega)
  have he (e) (he : e ∈ H.edges) : (encProd encNat encNat e).length ≤ 2 * n + 1 + n := by
    rcases h.names e he with he'|⟨ha,hb⟩
    · exact (element_length (encProd encNat encNat) he').trans (by
        change (encEdgeList G.edges).length ≤ _
        omega)
    · rw [length_encProd]
      have := hv ha
      have := hv hb
      omega
  have hn := G.length_vertices_add_length_edges_le_encGraph
  have hcount : H.edges.length ≤ n := h.edges.trans ((Nat.le_add_left _ _).trans hn)
  have hv' := length_encList_sublist encNat h.vertices
  rw [graph_length]
  exact Nat.add_le_add (show 2 * (encList encNat H.vertices).length + 1 ≤ n by omega)
    ((length_encList_le _ _ he).trans (Nat.mul_le_mul_right _ hcount))

theorem iterate (step : Cslib.Complexity.Graph → Cslib.Complexity.Graph)
    (hs : ∀ J, ContractionBound J (step J)) (k : ℕ) :
    ContractionBound G (step^[k] G) := by
  induction k with
  | zero => exact refl G
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hs _)

end ContractionBound

section Time

@[fun_prop] theorem contractName_polytime :
    ComputableInPolyTime (fun x : (List ℕ × ℕ) × ℕ => contractName x.1.1 x.1.2 x.2)
      (encProd (encProd (encList encNat) encNat) encNat) encNat := by
  unfold contractName
  fun_prop

@[fun_prop] theorem contract_polytime :
    ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
      contract x.1.1 x.1.2 x.2) (encProd (encProd encGraph (encList encNat)) encNat) encGraph := by
  unfold contract contractName
  dsimp only
  fun_prop

/-- Any polynomial-time choice of contractions can be iterated a
polynomial number of times, including steps that leave the graph fixed. -/
theorem iterate_contractions_polytime {α : Type} {encIn : α ↪ List Bool}
    {init : α → Cslib.Complexity.Graph} {count : α → ℕ}
    {step : Cslib.Complexity.Graph → Cslib.Complexity.Graph}
    (hc : ComputableInPolyTime count encIn encUnary)
    (hi : ComputableInPolyTime init encIn encGraph)
    (hs : ComputableInPolyTime step encGraph encGraph)
    (hb : ∀ H, ContractionBound H (step H)) :
    ComputableInPolyTime (fun x => step^[count x] (init x)) encIn encGraph := by
  refine ComputableInPolyTime.iterate hc hi hs
    (contractionEnvelope_polyBounded (size := fun G => (encGraph G).length)
      |>.comp (g := init) hi.polyBounded_length) ?_
  exact fun _ k _ => (ContractionBound.iterate step hb k).length

/-- Save each graph before its contraction, starting with the input.
These are the states used when lifting the result in reverse order. -/
def contractionTrace (step : Cslib.Complexity.Graph → Cslib.Complexity.Graph)
    (G : Cslib.Complexity.Graph) (n : ℕ) : List Cslib.Complexity.Graph :=
  (List.range n).map fun i => step^[i] G

theorem contractionTrace_polytime {step : Cslib.Complexity.Graph → Cslib.Complexity.Graph}
    (hs : ComputableInPolyTime step encGraph encGraph)
    (hb : ∀ H, ContractionBound H (step H)) :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => contractionTrace step x.1 x.2)
      (encProd encGraph encUnary) (encList encGraph) := by
  have hr : ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => List.range x.2)
      (encProd encGraph encUnary) (encList encUnary) := by fun_prop
  have hfst := ComputableInPolyTime.fst (encProd encGraph encUnary) encUnary
  have hsnd := ComputableInPolyTime.snd (encProd encGraph encUnary) encUnary
  exact ComputableInPolyTime.mapWithInput hr
    (iterate_contractions_polytime hsnd hfst.fst' hs hb)

end Time

end MAP.Backend
