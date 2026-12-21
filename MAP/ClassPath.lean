/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Split
public import MAP.SplitPath

/-!
# Prescribing the two contacts of an alternating path

Split the root into two terminals. In the chosen component, a vertex
may be adjacent to both terminals when it admits a label of each class.
Outside that component all edges stay at the original root. A path
through the two terminals must traverse only the chosen component
between them.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} (G : SimpleGraph V) (r : V) (C : Finset V) (L R : V → Prop)

/-- The new terminal receives L contacts in C. The original root
keeps R contacts in C and every contact outside C. -/
def classGraph : SimpleGraph (Option V) where
  Adj
    | none, none => False
    | none, some a | some a, none => a ∈ C ∧ G.Adj r a ∧ L a
    | some a, some b => G.Adj a b ∧ (a = r → b ∈ C → R b) ∧ (b = r → a ∈ C → R a)
  symm := ⟨by
    rintro (_|a) (_|b) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨by
    rintro (_|a) h
    · exact h
    · exact h.1.ne rfl⟩

instance classGraphDecidable [DecidableEq V] [DecidableRel G.Adj]
    [DecidablePred L] [DecidablePred R] : DecidableRel (classGraph G r C L R).Adj := by
  rintro (_|a) (_|b) <;> simp only [classGraph] <;> infer_instance

variable {G r C L R}

/-- Covering the contacts suffices for a split, even if L and R
overlap as predicates on vertices. -/
theorem classGraph_splits (hcover : ∀ v ∈ C, G.Adj r v → L v ∨ R v) :
    Splits G r (classGraph G r C L R) := by
  constructor
  · intro a b ha hb h
    exact ⟨h,fun e => False.elim (ha e),fun e => False.elim (hb e)⟩
  · intro b h
    by_cases hL : b ∈ C ∧ L b
    · exact .inr ⟨hL.1,h,hL.2⟩
    exact .inl ⟨h,fun _ hb => (hcover b hb h).resolve_left (fun hl => hL ⟨hb,hl⟩),
      fun e => False.elim (h.ne' e)⟩

/-- Connect the terminals through the chosen component, then use
connectivity of the original graph to reach every vertex. -/
theorem classGraph_connected (hc : G.Connected) (hr : r ∉ C)
    (hconn : (G.induce (C : Set V)).Connected)
    (hL : ∃ v ∈ C, G.Adj r v ∧ L v) (hR : ∃ v ∈ C, G.Adj r v ∧ R v)
    (hcover : ∀ v ∈ C, G.Adj r v → L v ∨ R v) :
    (classGraph G r C L R).Connected := by
  obtain ⟨a,ha,ha',hla⟩ := hL
  obtain ⟨b,hb,hb',hrb⟩ := hR
  let H := classGraph G r C L R
  have hs := classGraph_splits hcover
  have hne (x : (C : Set V)) : x.val ≠ r := fun h => hr (h ▸ x.property)
  let f : G.induce (C : Set V) →g H := {
    toFun := fun x => some x.val
    map_rel' := fun {x y} h => hs.internal x.val y.val (hne x) (hne y) h }
  have left : H.Adj none (some a) := ⟨ha,ha',hla⟩
  have right : H.Adj (some r) (some b) :=
    ⟨hb',fun _ _ => hrb,fun h => False.elim (hb'.ne' h)⟩
  apply hs.connected hc
  exact left.reachable.trans
    (((hconn.preconnected ⟨a,ha⟩ ⟨b,hb⟩).map f).trans right.symm.reachable)

private theorem chain_stays [DecidableEq V] {x : V} {l : List V}
    (hexit : ∀ u ∈ C, ∀ v, G.Adj u v → v ≠ r → v ∈ C)
    (hx : x ∈ C) (havoid : r ∉ x :: l) (hchain : (x :: l).IsChain G.Adj) :
    (x :: l).toFinset ⊆ C := by
  induction l generalizing x with
  | nil => simpa using hx
  | cons y ys ih =>
    obtain ⟨hxy,ht⟩ := List.isChain_cons_cons.mp hchain
    have hr : r ∉ y :: ys := fun h => havoid (List.mem_cons_of_mem _ h)
    have hy := hexit x hx y hxy (fun e => hr (e ▸ List.mem_cons_self))
    rw [List.toFinset_cons]
    exact insert_subset hx (ih hy hr ht)

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {M : Finset (Sym2 V)}

/-- In a component of G minus r, choose a simple alternating path
whose first and last vertices admit the two specified contact classes.
The path traverses the prescribed matching in complete pairs. -/
theorem class_path (fc : IsFactorCritical G) (hc : G.Connected)
    (hm : IsEdgeMatching G M) (hcov : matchedFinset M = univ.erase r)
    (hr : r ∉ C) (hconn : (G.induce (C : Set V)).Connected)
    (hexit : ∀ u ∈ C, ∀ v, G.Adj u v → v ≠ r → v ∈ C)
    (hL : ∃ v ∈ C, G.Adj r v ∧ L v) (hR : ∃ v ∈ C, G.Adj r v ∧ R v)
    (hcover : ∀ v ∈ C, G.Adj r v → L v ∨ R v) :
    ∃ (x : V) (l : List V) (N : Finset (Sym2 V)),
      L x ∧ R ((x :: l).getLast (List.cons_ne_nil _ _)) ∧ (x :: l).toFinset ⊆ C ∧
      (x :: l).Nodup ∧ IsEdgeMatching G N ∧ AlternatingPairs M N r (x :: l) := by
  classical
  have hcon := classGraph_connected hc hr hconn hL hR hcover
  obtain ⟨P,hp,hfull⟩ := (classGraph_splits hcover).perfect fc hcon
  obtain ⟨x,l,N,hx,hnd,havoid,hn,hpath,hlast⟩ :=
    split_path hm hcov (H := classGraph G r C L R) (fun h => hr h.1)
      (fun _ _ h => h.1) hp hfull
  have hsub := chain_stays hexit hx.1 havoid (hpath.chain hm hn).left_of_append
  have hmem := hsub (List.mem_toFinset.mpr (List.getLast_mem (List.cons_ne_nil x l)))
  exact ⟨x,l,N,hx.2.2,hlast.2.2 rfl hmem,hsub,hnd,hn,hpath⟩

end MAP.Matching
