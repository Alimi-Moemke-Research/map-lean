/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SavingMatching
public import RepairBackend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import Mathlib.Logic.Relation

/-!
# Extracting an alternating component

The component search uses the union of the old and new matchings.
Keeping the new pairs inside the component yields a matching of
exactly its vertices, and the old matching cannot leave it.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

abbrev encPiece := encProd encNames encEdges

def componentNames (vs : List ℕ) (old new : List (ℕ × ℕ)) (w : ℕ) : List ℕ :=
  componentFrom ⟨vs,old ++ new⟩ vs w

def piece (vs : List ℕ) (old new : List (ℕ × ℕ)) (w : ℕ) : List ℕ × List (ℕ × ℕ) :=
  let names := componentNames vs old new w
  (names,new.filter (fun a => decide (a.1 ∈ names ∧ a.2 ∈ names)))

abbrev PieceInput := (List ℕ × List (ℕ × ℕ)) × List (ℕ × ℕ) × ℕ
abbrev encPieceInput := encProd encPiece (encProd encEdges encNat)

@[fun_prop] theorem componentNames_polytime :
    ComputableInPolyTime (fun x : PieceInput => componentNames x.1.1 x.1.2 x.2.1 x.2.2)
      encPieceInput encNames := by
  exact componentFrom_polytime.comp
    (g := fun x : PieceInput =>
      (((⟨x.1.1,x.1.2 ++ x.2.1⟩ : Cslib.Complexity.Graph),x.1.1),x.2.2)) (by fun_prop)

@[fun_prop] theorem piece_polytime :
    ComputableInPolyTime (fun x : PieceInput => piece x.1.1 x.1.2 x.2.1 x.2.2)
      encPieceInput encPiece := by
  unfold piece
  fun_prop

variable {V : Type} [Fintype V] [DecidableEq V]
    {J : SimpleGraph V} [DecidableRel J.Adj] {r w v : V}
    {M P : Finset (Sym2 V)} {vs : List ℕ} (key : V ≃ {i // i ∈ vs})
    {old new : List (ℕ × ℕ)}
    (hM : IsEdgeMatching J M) (hP : IsEdgeMatching J P)
    (ho : ∀ a b, ((key a).val,(key b).val) ∈ old ∨ ((key b).val,(key a).val) ∈ old ↔
      s(a,b) ∈ M)
    (hn : ∀ a b, ((key a).val,(key b).val) ∈ new ∨ ((key b).val,(key a).val) ∈ new ↔
      s(a,b) ∈ P)

include hM hP ho hn

omit [DecidableEq V] in
private theorem componentNames_spec (a b : V) :
    (key b).val ∈ componentNames vs old new (key a).val ↔
      Relation.ReflTransGen (fun u z => s(u,z) ∈ M ∨ s(u,z) ∈ P) a b := by
  let H : Cslib.Complexity.Graph := ⟨vs,old ++ new⟩
  let step (u z : V) := s(u,z) ∈ M ∨ s(u,z) ∈ P
  have adj (u z : V) : H.induced.Adj (key u) (key z) ↔ step u z := by
    change H.toSimpleGraph.Adj (key u).val (key z).val ↔ _
    rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
    simp only [H,List.mem_append]
    rw [or_or_or_comm,ho,hn]
    refine and_iff_right_of_imp ?_
    intro h hEq
    have ha : J.Adj u z := J.mem_edgeFinset.mp (h.elim (fun h => hM.1 h) (fun h => hP.1 h))
    exact ha.ne (key.injective (Subtype.ext hEq))
  have inv (u z : {i // i ∈ vs}) (h : H.induced.Adj u z) : step (key.symm u) (key.symm z) :=
    (adj _ _).mp (by simpa using h)
  rw [componentNames,componentFrom_reachable H (key a) (key b),
    SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    have hh : Relation.ReflTransGen step (key.symm (key a)) (key.symm (key b)) :=
      Relation.ReflTransGen.lift (p := step) key.symm inv _ _ h
    simpa using hh
  · exact Relation.ReflTransGen.lift (r := step) (p := H.induced.Adj) key
      (fun u z => (adj u z).mpr) a b

theorem piece_spec (hr : r ∉ matchedFinset M) (hc : matchedFinset P = univ.erase r)
    (he : s(w,v) ∈ P) :
    let output := piece vs old new (key w).val
    ∃ T : Finset V, ∃ N : Finset (Sym2 V),
      (∀ a, (key a).val ∈ output.1 ↔ a ∈ T) ∧
      (∀ a b, ((key a).val,(key b).val) ∈ output.2 ∨ ((key b).val,(key a).val) ∈ output.2 ↔
        s(a,b) ∈ N) ∧
      w ∈ T ∧ r ∉ T ∧ (∀ p ∈ T, ∀ q, s(p,q) ∈ M → q ∈ T) ∧
      IsEdgeMatching J N ∧ matchedFinset N = T ∧ s(w,v) ∈ N ∧
      (∀ R : V → Prop, (∀ a ∈ T, ∀ c, s(a,c) ∈ M ∨ s(a,c) ∈ N → (R a ↔ R c)) →
        ∀ a ∈ T, ∀ c ∈ T, R a ↔ R c) := by
  let step (u z : V) := s(u,z) ∈ M ∨ s(u,z) ∈ P
  let T := univ.filter fun a => (key a).val ∈ componentNames vs old new (key w).val
  let N := P.filter fun a => ∀ x ∈ a, x ∈ T
  have name (a : V) : (key a).val ∈ componentNames vs old new (key w).val ↔ a ∈ T := by
    simp [T]
  have mem {a : V} : a ∈ T ↔ Relation.ReflTransGen step w a :=
    (name a).symm.trans (componentNames_spec key hM hP ho hn w a)
  have link (a b : V) : s(a,b) ∈ N ↔ s(a,b) ∈ P ∧ a ∈ T ∧ b ∈ T := by
    simp [N,Sym2.mem_iff]
  have hw : w ∈ T := mem.mpr .refl
  have hop {a c} (ha : a ∈ T) (h : step a c) : c ∈ T := mem.mpr ((mem.mp ha).tail h)
  have use {a c} (ha : a ∈ T) (h : s(a,c) ∈ P) : s(a,c) ∈ N :=
    (link a c).mpr ⟨h,ha,hop ha (.inr h)⟩
  have hr' : r ∉ matchedFinset P := by simp [hc]
  have hrT : r ∉ T := by
    intro h
    have hs := mem.mp h
    cases hs with
    | refl => exact hr' (mem_filter.mpr ⟨mem_univ _,_,he,Sym2.mem_mk_left ..⟩)
    | tail _ h =>
      rcases h with h | h
      · exact hr (mem_filter.mpr ⟨mem_univ _,_,h,Sym2.mem_mk_right ..⟩)
      · exact hr' (mem_filter.mpr ⟨mem_univ _,_,h,Sym2.mem_mk_right ..⟩)
  refine ⟨T,N,name,?_,hw,hrT,fun _ ha _ h => hop ha (.inl h),
    edgeMatching_subset hP (filter_subset _ _),?_,use hw he,?_⟩
  · intro a b
    simp only [piece,List.mem_filter,decide_eq_true_eq,name,link,← hn]
    tauto
  · ext a
    constructor
    · intro ha
      obtain ⟨_,e,he,hv⟩ := mem_filter.mp ha
      exact (mem_filter.mp he).2 _ hv
    · intro ha
      have hp : a ∈ matchedFinset P := by
        rw [hc]
        exact mem_erase.mpr ⟨fun h => hrT (h ▸ ha),mem_univ _⟩
      obtain ⟨_,e,he,hv⟩ := mem_filter.mp hp
      obtain ⟨b,rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact mem_filter.mpr ⟨mem_univ _,_,use ha he,Sym2.mem_mk_left ..⟩
  · intro R hR
    have hconst (a : V) (ha : a ∈ T) : R w ↔ R a := by
      have hh := mem.mp ha
      clear ha
      induction hh with
      | refl => exact Iff.rfl
      | tail h he ih =>
        have ht := mem.mpr h
        exact ih.trans (hR _ ht _ (Or.imp_right (use ht) he))
    exact fun a ha c hc => (hconst a ha).symm.trans (hconst c hc)

end MAP.Backend.Saving
