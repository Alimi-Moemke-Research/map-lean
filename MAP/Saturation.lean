/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Separator
public import MAP.Induced

/-!
# Reduction of the separator saturation query to maximum matching

The two vertex types explicitly include the isolated vertices on both
sides of the bipartite graph. A size query suffices for the greedy search.
-/

@[expose] public section

namespace MAP.Separator
open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

section Bipartite

variable {I J : Type*}

def incidenceGraph (R : I → J → Prop) : SimpleGraph (I ⊕ J) where
  Adj
    | .inl i, .inr j => R i j
    | .inr j, .inl i => R i j
    | _, _ => False
  symm := ⟨by rintro (i|j) (i'|j') h <;> exact h⟩
  loopless := ⟨by rintro (i|j) h <;> exact h⟩

instance incidenceGraphDecidable (R : I → J → Prop) [DecidableRel R] :
    DecidableRel (incidenceGraph R).Adj := by
  rintro (i|j) (i'|j') <;> simp only [incidenceGraph] <;> infer_instance

/-- The vertex list includes the two sides in their prescribed orders,
including any isolated vertices. -/
def incidenceVertices (left : List I) (right : List J) : List (I ⊕ J) :=
  left.map Sum.inl ++ right.map Sum.inr

/-- Emit each allowed pair in the left-to-right orientation. -/
def incidenceEdges (R : I → J → Prop) [DecidableRel R]
    (left : List I) (right : List J) : List ((I ⊕ J) × (I ⊕ J)) :=
  left.flatMap fun i =>
    (right.filter (fun j => decide (R i j))).map fun j => (Sum.inl i, Sum.inr j)

theorem mem_incidenceVertices {left : List I} {right : List J}
    (hl : ∀ i, i ∈ left) (hr : ∀ j, j ∈ right) (v : I ⊕ J) :
    v ∈ incidenceVertices left right := by
  cases v <;> simp [incidenceVertices,hl,hr]

theorem incidenceGraph_adj_iff (R : I → J → Prop) [DecidableRel R]
    {left : List I} {right : List J} (hl : ∀ i, i ∈ left) (hr : ∀ j, j ∈ right)
    (u v : I ⊕ J) :
    (incidenceGraph R).Adj u v ↔
      (u,v) ∈ incidenceEdges R left right ∨ (v,u) ∈ incidenceEdges R left right := by
  cases u <;> cases v <;> simp [incidenceGraph,incidenceEdges,hl,hr]

variable [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {R : I → J → Prop} [DecidableRel R]

omit [DecidableEq I] [DecidableEq J] in
/-- Every matching gives a partial injection from the left to the right,
with both endpoint maps indexed by the matching edges. -/
theorem matching_endpoints {M : Finset (Sym2 (I ⊕ J))}
    (h : IsEdgeMatching (incidenceGraph R) M) :
    ∃ (l : ↥M → I) (r : ↥M → J), Function.Injective l ∧ Function.Injective r ∧
      ∀ e, R (l e) (r e) ∧ e.val = s(Sum.inl (l e), Sum.inr (r e)) := by
  have ends (e : ↥M) :
      ∃ (i : I) (j : J), R i j ∧ e.val = s(Sum.inl i, Sum.inr j) := by
    have he := (incidenceGraph R).mem_edgeFinset.mp (h.1 e.property)
    obtain ⟨⟨u,v⟩,_⟩ := e
    cases u <;> cases v
    · exact False.elim he
    · exact ⟨_,_,he,rfl⟩
    · exact ⟨_,_,he,Sym2.eq_swap⟩
    · exact False.elim he
  choose l r he using ends
  have disjoint {a b : ↥M} (v : I ⊕ J) (ha : v ∈ a.val) (hb : v ∈ b.val) : a = b := by
    by_contra hn
    exact h.2 _ a.property _ b.property (mt Subtype.ext hn) v ⟨ha,hb⟩
  refine ⟨l,r,?_,?_,he⟩
  · intro a b hab
    apply disjoint (Sum.inl (l a))
    · rw [(he a).2]; simp
    · rw [(he b).2, hab]; simp
  · intro a b hab
    apply disjoint (Sum.inr (r a))
    · rw [(he a).2]; simp
    · rw [(he b).2, hab]; simp

/-- Only one edge can be assigned to each left vertex. -/
theorem incidenceGraph_max_le (R : I → J → Prop) [DecidableRel R] :
    maxMatchingSize (incidenceGraph R) ≤ Fintype.card I := by
  obtain ⟨M,hm,hsize⟩ := exists_isMaxEdgeMatching (incidenceGraph R)
  obtain ⟨l,_,hl,_⟩ := matching_endpoints hm
  simpa only [Fintype.card_coe, hsize] using Fintype.card_le_of_injective l hl

/-- Bipartite saturation is equivalent to equality in the cardinality bound. -/
theorem assignment_iff_size (R : I → J → Prop) [DecidableRel R] :
    (∃ f : I → J, Function.Injective f ∧ ∀ i, R i (f i)) ↔
      maxMatchingSize (incidenceGraph R) = Fintype.card I := by
  constructor
  · rintro ⟨f,hf,hR⟩
    let edge (i : I) : Sym2 (I ⊕ J) := s(Sum.inl i, Sum.inr (f i))
    have hed : Function.Injective edge := by
      intro i j he
      rcases Sym2.eq_iff.mp he with h | h
      · exact Sum.inl.inj h.1
      · cases h.1
    have hm : IsEdgeMatching (incidenceGraph R) (univ.image edge) := by
      constructor
      · intro e he
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        exact (incidenceGraph R).mem_edgeFinset.mpr (hR i)
      · intro e he e' he' hn v hv
        obtain ⟨i,_,rfl⟩ := mem_image.mp he
        obtain ⟨j,_,rfl⟩ := mem_image.mp he'
        have hij : i ≠ j := mt (congrArg edge) hn
        rcases Sym2.mem_iff.mp hv.1 with h | h <;> rcases Sym2.mem_iff.mp hv.2 with h' | h'
        · exact hij (Sum.inl.inj (h.symm.trans h'))
        · cases h.symm.trans h'
        · cases h.symm.trans h'
        · exact hij (hf (Sum.inr.inj (h.symm.trans h')))
    apply le_antisymm (incidenceGraph_max_le R)
    simpa only [card_image_of_injective _ hed, card_univ] using
      matching_card_le_max (incidenceGraph R) hm
  · intro he
    obtain ⟨M,hm,hsize⟩ := exists_isMaxEdgeMatching (incidenceGraph R)
    obtain ⟨l,r,hl,hr,hR⟩ := matching_endpoints hm
    have hcard : Fintype.card ↥M = Fintype.card I := by rw [Fintype.card_coe,hsize,he]
    let e := Equiv.ofBijective l ((Fintype.bijective_iff_injective_and_card l).mpr ⟨hl,hcard⟩)
    refine ⟨r ∘ e.symm, hr.comp e.symm.injective, fun i => ?_⟩
    have ha := (hR (e.symm i)).1
    change R (e (e.symm i)) (r (e.symm i)) at ha
    rwa [e.apply_symm_apply] at ha

end Bipartite

section Saturation

variable {A D : Type*} [DecidableEq A] [DecidableEq D]

/-- The deletion query for Section 3, with one left vertex per confined
component and one right vertex per surviving separator vertex. -/
abbrev saturationGraph (family : Finset D) (N : D → Finset A) (B : Finset A) (b : A) :=
  incidenceGraph (fun (d : ↥(confined family N B)) (a : ↥(B.erase b)) => a.val ∈ N d.val)

/-- The saturation test reduces to a single unweighted matching size query. -/
theorem saturates_iff_size (family : Finset D) (N : D → Finset A) (B : Finset A) (b : A) :
    Saturates family N B b ↔
      maxMatchingSize (saturationGraph family N B b) = (confined family N B).card := by
  let R (d : ↥(confined family N B)) (a : ↥(B.erase b)) := a.val ∈ N d.val
  have he := assignment_iff_size R
  rw [Fintype.card_coe] at he
  refine Iff.trans ?_ he
  constructor
  · rintro ⟨f,hf,hN⟩
    let g (d : ↥(confined family N B)) : ↥(B.erase b) :=
      ⟨f d, erase_subset_erase b (mem_filter.mp d.property).2 (hN d)⟩
    exact ⟨g, fun _ _ h => hf (congrArg Subtype.val h), fun d => (mem_erase.mp (hN d)).2⟩
  · rintro ⟨g,hg,hR⟩
    exact ⟨Subtype.val ∘ g, Subtype.val_injective.comp hg,
      fun d => mem_erase.mpr ⟨(mem_erase.mp (g d).property).1,hR d⟩⟩

/-- Turn cardinality answers into the Boolean predicate expected by search.
The argument size S b is the size of a maximum matching in saturationGraph
for S and b. The specification does not enumerate candidate subsets. -/
def saturationTest (family : Finset D) (N : D → Finset A)
    (size : Finset A → A → ℕ) (B : Finset A) (b : A) : Bool :=
  decide (size B b = (confined family N B).card)

theorem saturationTest_spec {family : Finset D} {N : D → Finset A}
    {size : Finset A → A → ℕ} {B : Finset A} {b : A}
    (hsize : size B b = maxMatchingSize (saturationGraph family N B b)) :
    saturationTest family N size B b = true ↔ Saturates family N B b := by
  rw [saturationTest,decide_eq_true_iff,hsize,saturates_iff_size]

/-- Matching sizes suffice for a full pass of the separator search. -/
theorem search_of_size {family : Finset D} {N : D → Finset A} {B : Finset A}
    (hB : B.Nonempty) (hcard : B.card ≤ family.card)
    (hsub : ∀ d ∈ family, N d ⊆ B) (hne : ∀ d ∈ family, (N d).Nonempty)
    {size : Finset A → A → ℕ}
    (hsize : ∀ S ⊆ B, ∀ b ∈ S, size S b = maxMatchingSize (saturationGraph family N S b))
    {order : List A} (horder : ∀ b ∈ B, b ∈ order) :
    let F := search (saturationTest family N size) order B
    F ⊆ B ∧ Minimal family N F :=
  search_spec hB hcard hsub hne (fun S hS b hb => saturationTest_spec (hsize S hS b hb)) horder

end Saturation
end MAP.Separator
