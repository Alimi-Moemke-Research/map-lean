/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Endpoint
public import MAP.Preserve

/-!
# Enlarging the active set in the endpoint graph

Activating a block contracts both of its endpoints to the root. The
flexibility choices on surviving blocks stay fixed, and each original
link between surviving tags retains its label.
-/

@[expose] public section
namespace MAP.Endpoint

open Finset
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} (G : Network V F E) (A B : Finset G.Block)
    [DecidableEq V] [DecidableEq F]

/-- Collapse all newly active pairs to the root. -/
def collapse : Point G A → Point G B
  | none => none
  | some (b,t) => if h : b.val ∈ B then none else some (⟨b.val,h⟩,t)

/-- The corresponding map on block identifiers. -/
def collapseTag : Option G.Block → Option G.Block
  | none => none
  | some b => if b ∈ B then none else some b

@[simp] theorem collapse_root : collapse G A B none = none := rfl

omit [DecidableEq V] [DecidableEq F] in
@[simp] theorem tag_none {p : Point G A} : tag G A p = none ↔ p = none := by
  cases p <;> simp [tag]

@[simp] theorem tag_collapse (p : Point G A) :
    tag G B (collapse G A B p) = collapseTag G B (tag G A p) := by
  rcases p with _ | ⟨b,t⟩
  · rfl
  by_cases hb : b.val ∈ B <;> simp [tag,collapse,collapseTag,hb]

theorem collapse_surjective (hAB : A ⊆ B) : Function.Surjective (collapse G A B) := by
  rintro (_ | ⟨b,t⟩)
  · exact ⟨none,rfl⟩
  refine ⟨some (⟨b.val,fun h => b.property (hAB h)⟩,t),?_⟩
  simp [collapse,b.property]

theorem collapse_inj (p q : Point G A) (hn : collapse G A B p ≠ none)
    (he : collapse G A B p = collapse G A B q) : p = q := by
  rcases p with _ | ⟨b,t⟩
  · exact False.elim (hn rfl)
  rcases q with _ | ⟨c,u⟩
  · exact False.elim (hn he)
  have hb : b.val ∉ B := fun h => hn (by simp [collapse,h])
  have hc : c.val ∉ B := fun h => hn (he.trans (by simp [collapse,h]))
  simpa [collapse,hb,hc,Subtype.ext_iff] using he

theorem flexible_collapseTag (S : Finset F) {d : Option G.Block} (h : flexible G S d) :
    flexible G S (collapseTag G B d) := by
  cases d with
  | none => trivial
  | some b =>
    by_cases hb : b ∈ B
    · simp [collapseTag,hb,flexible]
    · simpa only [collapseTag,ite_eq_right hb] using h

variable [Fintype F] (hm : G.FreeMatching) (o : Orientation G) (S : Finset F)

theorem collapse_project (hAB : A ⊆ B) (v : V) :
    collapse G A B (project G A hm o v) = project G B hm o v := by
  by_cases hv : G.blockOf hm v ∈ A
  · simp [project,hv,hAB hv]
  · simp [project,hv,collapse]

theorem collapse_admits (hAB : A ⊆ B) {x : V} {p : Point G A}
    (h : Admits G A hm o S x p) : Admits G B hm o S x (collapse G A B p) := by
  rw [Admits,← collapse_project G A B hm o hAB,tag_collapse,tag_collapse]
  exact ⟨congrArg (collapseTag G B) h.1,
    h.2.imp (congrArg (collapse G A B)) (flexible_collapseTag G B S)⟩

/-- A paid edge between distinct surviving blocks keeps its label. -/
theorem collapse_link (hAB : A ⊆ B) {p q : Point G A} {e : E}
    (h : Link G A hm o S p q e)
    (hne : tag G B (collapse G A B p) ≠ tag G B (collapse G A B q)) :
    Link G B hm o S (collapse G A B p) (collapse G A B q) e := by
  obtain ⟨_,x,y,he,hx,hy⟩ := h
  exact ⟨hne,x,y,he,collapse_admits G A B hm o S hAB hx,collapse_admits G A B hm o S hAB hy⟩

theorem collapse_adj (hAB : A ⊆ B) (p q : Point G A) (h : (graph G A hm o S).Adj p q)
    (hne : collapse G A B p ≠ collapse G A B q) :
    (graph G B hm o S).Adj (collapse G A B p) (collapse G A B q) := by
  refine ⟨hne,?_⟩
  by_cases ht : tag G B (collapse G A B p) = tag G B (collapse G A B q)
  · exact .inl ht
  have htag : tag G A p ≠ tag G A q := fun he => ht (by rw [tag_collapse,tag_collapse,he])
  obtain ⟨e,he⟩ := h.2.resolve_left htag
  exact .inr ⟨e,collapse_link G A B hm o S hAB he ht⟩

omit [Fintype F] in
/-- The identifiers of surviving endpoints do not change. -/
theorem surviving_tag {p : Point G A} (h : collapse G A B p ≠ none) :
    tag G B (collapse G A B p) = tag G A p := by
  rcases p with _ | ⟨b,t⟩
  · exact False.elim (h rfl)
  have hb : b.val ∉ B := fun hb => h (by simp [collapse,hb])
  simp [collapse,hb,tag]

theorem lift_admits (hAB : A ⊆ B) {x : V} {q : Point G B}
    (h : Admits G B hm o S x q) :
    ∃ p, collapse G A B p = q ∧ Admits G A hm o S x p := by
  by_cases he : q = project G B hm o x
  · exact ⟨_,(collapse_project G A B hm o hAB x).trans he.symm,⟨rfl,.inl rfl⟩⟩
  have hn : q ≠ none := by
    intro hq
    have hp := (tag_none G B).mp (h.1.symm.trans ((tag_none G B).mpr hq))
    exact he (hq.trans hp.symm)
  obtain ⟨p,rfl⟩ := collapse_surjective G A B hAB q
  have htag := h.1
  rw [← collapse_project G A B hm o hAB x] at htag
  have hn' : collapse G A B (project G A hm o x) ≠ none :=
    fun hn' => hn ((tag_none G B).mp (htag.trans ((tag_none G B).mpr hn')))
  rw [surviving_tag G A B hn,surviving_tag G A B hn'] at htag
  refine ⟨p,rfl,htag,.inr ?_⟩
  rw [← surviving_tag G A B hn]
  exact h.2.resolve_left he

/-- All links in the contracted graph are images of links with
the same paid label in the original endpoint graph. -/
theorem lift_link (hAB : A ⊆ B) {p q : Point G B} {e : E}
    (h : Link G B hm o S p q e) :
    ∃ a b, collapse G A B a = p ∧ collapse G A B b = q ∧ Link G A hm o S a b e := by
  obtain ⟨hne,x,y,he,hx,hy⟩ := h
  obtain ⟨a,rfl,ha⟩ := lift_admits G A B hm o S hAB hx
  obtain ⟨b,rfl,hb⟩ := lift_admits G A B hm o S hAB hy
  exact ⟨a,b,rfl,rfl,fun ht => hne (by rw [tag_collapse,tag_collapse,ht]),x,y,he,ha,hb⟩

/-- Contracting gives exactly the new graph, with loops discarded. -/
theorem adj_iff_collapse (hAB : A ⊆ B) {p q : Point G B} :
    (graph G B hm o S).Adj p q ↔ p ≠ q ∧
      ∃ a b, collapse G A B a = p ∧ collapse G A B b = q ∧ (graph G A hm o S).Adj a b := by
  constructor
  · rintro ⟨hne,h⟩
    refine ⟨hne,?_⟩
    rcases h with ht | ⟨e,he⟩
    · obtain ⟨a,rfl⟩ := collapse_surjective G A B hAB p
      obtain ⟨b,rfl⟩ := collapse_surjective G A B hAB q
      have ha : collapse G A B a ≠ none :=
        fun h => hne (h.trans ((tag_none G B).mp (ht.symm.trans ((tag_none G B).mpr h))).symm)
      have hb : collapse G A B b ≠ none :=
        fun h => ha ((tag_none G B).mp (ht.trans ((tag_none G B).mpr h)))
      rw [surviving_tag G A B ha,surviving_tag G A B hb] at ht
      exact ⟨a,b,rfl,rfl,fun h => hne (congrArg _ h),.inl ht⟩
    · obtain ⟨a,b,rfl,rfl,hab⟩ := lift_link G A B hm o S hAB he
      exact ⟨a,b,rfl,rfl,fun h => hne (congrArg _ h),.inr ⟨e,hab⟩⟩
  · rintro ⟨hne,a,b,rfl,rfl,hadj⟩
    exact collapse_adj G A B hm o S hAB a b hadj hne

variable [Fintype V]

/-- The matching covers precisely the two endpoints of every inactive block. -/
theorem matching_coverage : matchedFinset (matching G A) = univ.erase none := by
  ext p
  constructor
  · intro hp
    exact mem_erase.mpr ⟨fun h => matching_misses_root G A (h ▸ hp),mem_univ _⟩
  · rintro hp
    rcases p with _ | ⟨b,t⟩
    · exact False.elim ((mem_erase.mp hp).1 rfl)
    exact mem_filter.mpr ⟨mem_univ _,_,pair_mem G A b,by cases t <;> simp⟩

/-- The contracted set is closed under the matching. -/
theorem collapse_matching (p q : Point G A) (hpq : s(p,q) ∈ matching G A)
    (hp : collapse G A B p = none) : collapse G A B q = none := by
  apply (tag_none G B).mp
  rw [tag_collapse,← matching_tag G A hpq,← tag_collapse,hp]
  rfl

variable [Fintype E]

/-- With fixed flexibility flags, any enlargement of the active set
preserves factor-criticality of the auxiliary graph. -/
theorem factorCritical_mono (hAB : A ⊆ B) (h : IsFactorCritical (graph G A hm o S)) :
    IsFactorCritical (graph G B hm o S) :=
  MAP.Matching.factorCritical_contract h (matching_ok G A hm o S) (matching_coverage G A)
    (collapse_surjective G A B hAB) (collapse_root G A B) (collapse_inj G A B)
    (collapse_adj G A B hm o S hAB) (collapse_matching G A B)

end MAP.Endpoint
