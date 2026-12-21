/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WContract
public import Mathlib.Data.List.Forall2
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-!
# Size of a weighted graph under repeated contractions

Each edge row keeps its weight. An endpoint either retains its original
name or takes a name from the initial vertex list. Thus even a malformed
row with an undeclared endpoint has a uniform bound on its encoded size.
-/

@[expose] public section
namespace MAP.Backend.WCut

open Cslib.Complexity Turing.MultiTapeTM

/-- The order of rows is preserved, including parallel copies and loops. -/
structure Bounded (G H : WGraph) : Prop where
  vertices : H.1.Sublist G.1
  rows : List.Forall₂ (fun e f : WEdge =>
    f.1 = e.1 ∧ (f.2.1 = e.2.1 ∨ f.2.1 ∈ G.1) ∧ (f.2.2 = e.2.2 ∨ f.2.2 ∈ G.1)) G.2 H.2

/-- For an input of n bits there are at most n rows, each carrying
three fields of at most n bits, plus the product and list delimiters. -/
def envelope (n : ℕ) : ℕ := n + n * (2 * (5 * n + 2) + 1)

theorem envelope_polyBounded {α : Type*} {size : α → ℕ} :
    PolyBounded size (fun x => envelope (size x)) :=
  .add .self (.mul .self (.add (.mul (.const 2)
    (.add (.mul (.const 5) .self) (.const 2))) (.const 1)))

private theorem element_bound {α : Type} (enc : α ↪ List Bool) {xs : List α} {x : α}
    (hx : x ∈ xs) : (enc x).length ≤ (encList enc xs).length := by
  have h := length_encList_sublist enc (List.singleton_sublist.mpr hx)
  rw [encList_cons,List.length_append,length_delimit] at h
  omega

namespace Bounded

theorem refl (G : WGraph) : Bounded G G :=
  ⟨.refl _,List.forall₂_same.mpr fun _ _ => ⟨rfl,.inl rfl,.inl rfl⟩⟩

variable {G H J : WGraph}

theorem trans (h : Bounded G H) (h' : Bounded H J) : Bounded G J := by
  refine ⟨h'.vertices.trans h.vertices,
    List.forall₂_of_length_eq_of_get (h.rows.length_eq.trans h'.rows.length_eq) ?_⟩
  intro i hi hj
  have hh : i < H.2.length := h.rows.length_eq ▸ hi
  obtain ⟨hw,hx,hy⟩ := h.rows.get hi hh
  obtain ⟨hw',hx',hy'⟩ := h'.rows.get hh hj
  have hname {x y z : ℕ} (a : y = x ∨ y ∈ G.1) (b : z = y ∨ z ∈ H.1) :
      z = x ∨ z ∈ G.1 := b.elim (fun he => he.symm ▸ a) (fun hz => .inr (h.vertices.subset hz))
  exact ⟨hw'.trans hw,hname hx hx',hname hy hy'⟩

theorem contract (h : Bounded G H) (t : ℕ) {s : ℕ} (hs : s ∈ H.1) :
    Bounded G (WCut.contract H t s) := by
  apply h.trans
  refine ⟨contract_vertices_sublist H t s,?_⟩
  have hn (x : ℕ) : rename t s x = x ∨ rename t s x ∈ H.1 := by
    unfold rename
    split
    · exact .inr hs
    exact .inl rfl
  unfold WCut.contract
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun e _ => ⟨rfl,hn e.2.1,hn e.2.2⟩

theorem length (h : Bounded G H) : (encWGraph H).length ≤ envelope (encWGraph G).length := by
  let n := (encWGraph G).length
  have hn : 2 * (encList encNat G.1).length + 1 + (encList encWEdge G.2).length = n :=
    (length_encProd encNames (encList encWEdge) G).symm
  have hv {x : ℕ} (hx : x ∈ G.1) : (encNat x).length ≤ n :=
    (element_bound encNat hx).trans (by omega)
  have he (f : WEdge) (hf : f ∈ H.2) : (encWEdge f).length ≤ 5 * n + 2 := by
    obtain ⟨⟨i,hi⟩,rfl⟩ := List.mem_iff_get.mp hf
    have hg : i < G.2.length := by rwa [h.rows.length_eq]
    obtain ⟨hw,hx,hy⟩ := h.rows.get hg hi
    have hr : (encWEdge (G.2.get ⟨i,hg⟩)).length ≤ n :=
      (element_bound encWEdge (List.get_mem _ _)).trans (by omega)
    simp only [encWEdge,length_encProd] at hr ⊢
    rw [hw]
    have hname {x y : ℕ} (a : x = y ∨ x ∈ G.1) (b : (encNat y).length ≤ n) :
        (encNat x).length ≤ n := a.elim (fun h => h.symm ▸ b) hv
    have := hname hx (by omega)
    have := hname hy (by omega)
    omega
  have hc : H.2.length ≤ n := by
    rw [← h.rows.length_eq]
    exact (length_le_length_encList encWEdge _).trans (by omega)
  have hv' := length_encList_sublist encNat h.vertices
  rw [encWGraph,length_encProd]
  exact Nat.add_le_add (show 2 * (encList encNat H.1).length + 1 ≤ n by omega)
    ((length_encList_le encWEdge _ he).trans (Nat.mul_le_mul_right _ hc))

/-- A uniform size invariant for every intermediate state of a graph iteration. -/
theorem iterate (G : WGraph) (step : WGraph → WGraph)
    (hs : ∀ H, Bounded H (step H)) (n : ℕ) : Bounded G (step^[n] G) := by
  induction n with
  | zero => exact refl G
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hs _)

end Bounded
end MAP.Backend.WCut
