/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Blocks
public import MAP.Flexibility

/-!
# The endpoint graph

Each inactive block has two endpoints and the active blocks together
give one root. The orientation distinguishes the two original vertices
of a genuine pair. An unmatched vertex always has two available copies.
Only links between different blocks may change their attachments.
-/

@[expose] public section
namespace MAP.Endpoint

open Finset Cslib.Multigraph MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} (G : Network V F E)

/-- Assign opposite sides to the two vertices of each genuine pair. -/
structure Orientation where
  side : V → Bool
  separates : ∀ f x y, G.free f = s(x,y) → side x ≠ side y

variable (A : Finset G.Block) [DecidableEq V] [DecidableEq F]

/-- Every block outside the active set will have a matched pair. -/
abbrev Inactive := {b : G.Block // b ∉ A}

/-- The root is none. -/
abbrev Point := Option (Inactive G A × Bool)

instance pointDecidableEq : DecidableEq (Point G A) :=
  inferInstanceAs (DecidableEq (Option (Inactive G A × Bool)))

/-- Identify the two sides of one block. -/
def tag : Point G A → Option G.Block
  | none => none
  | some (b,_) => some b.val

/-- All singleton blocks are flexible, including both artificial endpoints. -/
def flexible (S : Finset F) : Option G.Block → Prop
  | none => True
  | some (.inr _) => True
  | some (.inl f) => f ∈ S

instance flexibleDecidable (S : Finset F) (b : Option G.Block) :
    Decidable (flexible G S b) := by
  rcases b with _ | (f|v) <;> simp only [flexible] <;> infer_instance

variable [Fintype F] (hm : G.FreeMatching) (o : Orientation G)

omit [DecidableEq F] in
include hm in
theorem orientation_exists : Nonempty (Orientation G) := by
  have ex (f : F) : ∃ v, v ∈ G.free f := by
    obtain ⟨x,y⟩ := G.free f
    exact ⟨x,Sym2.mem_mk_left ..⟩
  choose first hfirst using ex
  let side (v : V) := decide (∃ f, v ∈ G.free f ∧ first f = v)
  refine ⟨side,?_⟩
  intro f x y hxy
  have hs (v : V) (hv : v ∈ G.free f) : side v = true ↔ first f = v := by
    simp only [side,decide_eq_true_eq]
    constructor
    · rintro ⟨g,hg,h⟩
      rwa [G.free_unique hm hv hg]
    · exact fun h => ⟨f,hv,h⟩
  have hx := hs x (by rw [hxy]; simp)
  have hy := hs y (by rw [hxy]; simp)
  have hne : x ≠ y := by simpa [hxy,Sym2.mk_isDiag_iff] using G.free_loopless f
  have hf := hfirst f
  rw [hxy,Sym2.mem_iff] at hf
  intro heq
  rw [heq] at hx
  rcases hf with he | he
  · exact hne (he.symm.trans (hy.mp (hx.mpr he)))
  · exact hne ((hx.mp (hy.mpr he)).symm.trans he)

/-- Original incidence, before any changes of attachment. -/
def project (v : V) : Point G A :=
  if h : G.blockOf hm v ∈ A then none else some (⟨G.blockOf hm v,h⟩,o.side v)

@[simp] theorem project_none {v : V} :
    project G A hm o v = none ↔ G.blockOf hm v ∈ A := by
  unfold project
  split <;> simp_all

@[simp] theorem project_some {v : V} {b : Inactive G A} {t : Bool} :
    project G A hm o v = some (b,t) ↔ G.blockOf hm v = b.val ∧ o.side v = t := by
  unfold project
  split
  next h =>
    simp only [reduceCtorEq, false_iff,not_and]
    exact fun hb _ => b.property (hb ▸ h)
  next h => simp [Subtype.ext_iff]

@[simp] theorem tag_project (v : V) :
    tag G A (project G A hm o v) = if G.blockOf hm v ∈ A then none else some (G.blockOf hm v) := by
  unfold project
  split <;> simp_all [tag]

/-- An available incidence either uses the original endpoint or moves
within a flexible block. -/
def Admits (S : Finset F) (x : V) (p : Point G A) : Prop :=
  tag G A p = tag G A (project G A hm o x) ∧
    (p = project G A hm o x ∨ flexible G S (tag G A p))

/-- A realization of one original label between distinct uncontracted
blocks or between an inactive block and the root. -/
def Link (S : Finset F) (p q : Point G A) (e : E) : Prop :=
  tag G A p ≠ tag G A q ∧ ∃ x y, G.paid e = s(x,y) ∧
    Admits G A hm o S x p ∧ Admits G A hm o S y q

/-- Free adjacency within a pair, or an available realization of a
paid link across blocks. A paid label parallel to its own free pair
adds no adjacency to the auxiliary simple graph. -/
def graph (S : Finset F) : SimpleGraph (Point G A) where
  Adj p q := p ≠ q ∧ (tag G A p = tag G A q ∨ ∃ e, Link G A hm o S p q e)
  loopless := ⟨fun _ h => h.1 rfl⟩
  symm := ⟨by
    rintro p q ⟨hne,h | ⟨e,h,x,y,he,hx,hy⟩⟩
    · exact ⟨hne.symm,.inl h.symm⟩
    · exact ⟨hne.symm,.inr ⟨e,h.symm,y,x,he.trans Sym2.eq_swap,hy,hx⟩⟩⟩

variable [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
instance admitsDecidable (S : Finset F) (x : V) (p : Point G A) :
    Decidable (Admits G A hm o S x p) := by
  unfold Admits
  infer_instance

omit [Fintype E] in
instance linkDecidable (S : Finset F) (p q : Point G A) (e : E) :
    Decidable (Link G A hm o S p q e) := by
  unfold Link
  infer_instance

instance graphDecidable (S : Finset F) : DecidableRel (graph G A hm o S).Adj := by
  intro p q
  simp only [graph]
  infer_instance

omit [Fintype E] [Fintype V] in
theorem monotone : Monotone (graph G A hm o) := by
  intro S T hST p q hpq
  have step {x : V} {v : Point G A} (h : Admits G A hm o S x v) :
      Admits G A hm o T x v := by
    refine ⟨h.1,h.2.imp_right ?_⟩
    cases tag G A v with
    | none => exact id
    | some b => cases b <;> first | exact id | exact fun h => hST h
  refine ⟨hpq.1,hpq.2.imp_right ?_⟩
  rintro ⟨e,h,x,y,he,hx,hy⟩
  exact ⟨e,h,x,y,he,step hx,step hy⟩

omit [Fintype E] [Fintype V] in
/-- Each flexible pair is interchangeable away from its own free edge. -/
theorem shift (S : Finset F) {p q z : Point G A}
    (ht : tag G A p = tag G A q) (hf : flexible G S (tag G A p))
    (hadj : (graph G A hm o S).Adj p z) (hne : q ≠ z) : (graph G A hm o S).Adj q z := by
  refine ⟨hne,?_⟩
  rcases hadj.2 with he | ⟨e,h,x,y,he,hx,hy⟩
  · exact .inl (ht.symm.trans he)
  · exact .inr ⟨e,fun h' => h (ht.trans h'),x,y,he,
      ⟨ht.symm.trans hx.1,.inr (ht ▸ hf)⟩,hy⟩

/-- The free matching has one edge per inactive block. -/
def matching : Finset (Sym2 (Point G A)) :=
  (univ : Finset (Inactive G A)).image fun b => s(some (b,false),some (b,true))

omit [Fintype E] in
theorem matching_card :
    2 * (matching G A).card + 1 = Fintype.card (Point G A) := by
  let pair : Inactive G A → Sym2 (Point G A) := fun b => s(some (b,false),some (b,true))
  have hi : Function.Injective pair := by
    intro b c h
    rcases Sym2.eq_iff.mp h with h | h
    · exact (Prod.mk.inj (Option.some.inj h.1)).1
    · cases (Prod.mk.inj (Option.some.inj h.1)).2
  change 2 * (univ.image pair).card + 1 = Fintype.card (Option (Inactive G A × Bool))
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_option,Fintype.card_prod,
    Fintype.card_bool,mul_comm]

omit [Fintype E] in
theorem matching_misses_root : none ∉ matchedFinset (matching G A) := by
  intro h
  obtain ⟨_,e,he,hne⟩ := mem_filter.mp h
  obtain ⟨b,_,rfl⟩ := mem_image.mp he
  simp at hne

omit [Fintype E] in
theorem pair_mem (b : Inactive G A) :
    s(some (b,false),some (b,true)) ∈ matching G A :=
  mem_image.mpr ⟨b,mem_univ _,rfl⟩

omit [Fintype E] in
theorem matching_tag {p q : Point G A} (h : s(p,q) ∈ matching G A) :
    tag G A p = tag G A q := by
  obtain ⟨b,_,he⟩ := mem_image.mp h
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

theorem matching_ok (S : Finset F) :
    IsEdgeMatching (graph G A hm o S) (matching G A) := by
  constructor
  · intro e he
    obtain ⟨b,_,rfl⟩ := mem_image.mp he
    exact (graph G A hm o S).mem_edgeFinset.mpr ⟨by simp,.inl rfl⟩
  · intro e he f hf hne v hv
    obtain ⟨b,_,rfl⟩ := mem_image.mp he
    obtain ⟨c,_,rfl⟩ := mem_image.mp hf
    have hbc : b ≠ c := by rintro rfl; exact hne rfl
    rcases Sym2.mem_iff.mp hv.1 with h | h <;> rcases Sym2.mem_iff.mp hv.2 with h' | h'
      <;> exact hbc (Prod.mk.inj (Option.some.inj (h.symm.trans h'))).1

omit [Fintype E] [Fintype V] in
theorem project_free (S : Finset F) :
    toSimpleGraph (Sym2.map (project G A hm o) ∘ G.free) ≤ graph G A hm o S := by
  intro p q hpq
  obtain ⟨hne,f,hf⟩ := toSimpleGraph_adj.mp hpq
  refine ⟨hne,.inl ?_⟩
  obtain ⟨a,b,hab⟩ : ∃ a b, G.free f = s(a,b) := by
    obtain ⟨a,b⟩ := G.free f
    exact ⟨a,b,rfl⟩
  have he := G.blockOf_free hm f
  rw [hab,Sym2.map_mk,Sym2.mk_isDiag_iff] at he
  rw [Function.comp_apply,hab,Sym2.map_mk,Sym2.eq_iff] at hf
  rcases hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp only [tag_project,he]

omit [Fintype E] [Fintype V] in
theorem project_paid (S : Finset F) :
    toSimpleGraph (Sym2.map (project G A hm o) ∘ G.paid) ≤ graph G A hm o S := by
  intro p q hpq
  obtain ⟨hne,e,he⟩ := toSimpleGraph_adj.mp hpq
  refine ⟨hne,?_⟩
  by_cases ht : tag G A p = tag G A q
  · exact .inl ht
  refine .inr ⟨e,ht,?_⟩
  obtain ⟨a,b,hab⟩ : ∃ a b, G.paid e = s(a,b) := by
    obtain ⟨a,b⟩ := G.paid e
    exact ⟨a,b,rfl⟩
  rw [Function.comp_apply,hab,Sym2.map_mk,Sym2.eq_iff] at he
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨a,b,hab,⟨rfl,.inl rfl⟩,⟨rfl,.inl rfl⟩⟩
  · exact ⟨b,a,hab.trans Sym2.eq_swap,⟨rfl,.inl rfl⟩,⟨rfl,.inl rfl⟩⟩

omit [Fintype E] in
/-- If the free mate cannot use an outgoing adjacency yet, this
block must be a genuine pair and inserting its label suffices. -/
theorem supply (S : Finset F) {p q z : Point G A} (hpair : s(p,q) ∈ matching G A)
    (hadj : (graph G A hm o S).Adj p z) (hne : q ≠ z)
    (hmiss : ¬ (graph G A hm o S).Adj q z) :
    ∃ f : F, (graph G A hm o (insert f S)).Adj q z := by
  have ht := matching_tag G A hpair
  have hno : ¬ flexible G S (tag G A p) :=
    fun h => hmiss (shift G A hm o S ht h hadj hne)
  have ex : ∃ f : F, flexible G (insert f S) (tag G A p) := by
    rcases he : tag G A p with _ | (f|v)
    · rw [he] at hno; exact False.elim (hno trivial)
    · exact ⟨f,mem_insert_self _ _⟩
    · rw [he] at hno; exact False.elim (hno trivial)
  obtain ⟨f,hf⟩ := ex
  exact ⟨f,shift G A hm o _ ht hf (monotone G A hm o (subset_insert _ _) hadj) hne⟩

theorem supplies_edge : SuppliesEdge (graph G A hm o) (matching G A) none := by
  intro S D T hc b hb u z hbu hu h hmiss hz hout
  exact supply G A hm o S hbu h (fun he => hout (he ▸ hu)) hmiss

omit [Fintype E] in
/-- The pullback of a reachable set has no crossing labels whenever
all noncollapsed adjacencies are in the endpoint graph. -/
private theorem reachable_cut_empty {I : Type} [Fintype I] (ends : I → Sym2 V)
    (J : SimpleGraph (Point G A)) (h : toSimpleGraph (Sym2.map (project G A hm o) ∘ ends) ≤ J)
    (U : Finset V) (hu : ∀ v, v ∈ U ↔ J.Reachable none (project G A hm o v)) :
    edgeCut ends U = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨x,hx,y,hy,he⟩ := mem_edgeCut.mp hi
  apply mem_compl.mp hy
  rw [hu] at hx ⊢
  by_cases hxy : project G A hm o x = project G A hm o y
  · exact hxy ▸ hx
  have hadj : J.Adj (project G A hm o x) (project G A hm o y) :=
    h (toSimpleGraph_adj.mpr ⟨hxy,i,by rw [Function.comp_apply,he,Sym2.map_mk]⟩)
  exact hx.trans hadj.reachable

variable [DecidableEq E]

/-- Feasibility of the full labelled input guarantees connectivity
for every nonempty active set and every choice of flexible pairs. -/
theorem connected (S : Finset F) (hactive : A.Nonempty) (hfull : G.Feasible univ) :
    (graph G A hm o S).Connected := by
  classical
  let J := graph G A hm o S
  let U := univ.filter fun v => J.Reachable none (project G A hm o v)
  have hu (v : V) : v ∈ U ↔ J.Reachable none (project G A hm o v) :=
    mem_filter.trans (and_iff_right (mem_univ _))
  have hall : U = univ := by
    obtain ⟨b,hb⟩ := hactive
    obtain ⟨v,hv⟩ := G.blockOf_surjective hm b
    have hu0 : v ∈ U := by
      rw [hu,(project_none G A hm o).mpr (hv.symm ▸ hb)]
    by_contra hne
    have hcut := hfull U ⟨⟨v,hu0⟩,hne⟩
    rw [reachable_cut_empty G A hm o G.free J (project_free G A hm o S) U hu,
      reachable_cut_empty G A hm o G.paid J (project_paid G A hm o S) U hu] at hcut
    simp at hcut
  have reach (p : Point G A) : J.Reachable none p := by
    rcases p with _ | ⟨b,t⟩
    · exact SimpleGraph.Reachable.rfl
    obtain ⟨v,hv⟩ := G.blockOf_surjective hm b.val
    have h := (hu v).mp (hall.symm ▸ mem_univ v)
    by_cases he : project G A hm o v = some (b,t)
    · exact he ▸ h
    have hadj : J.Adj (project G A hm o v) (some (b,t)) := by
      refine ⟨he,.inl ?_⟩
      rw [tag_project,hv,ite_eq_right b.property]
      rfl
    exact h.trans hadj.reachable
  exact { preconnected := fun p q => (reach p).symm.trans (reach q), nonempty := ⟨none⟩ }

/-- The abstract flexibility construction now uses the concrete
auxiliary graph. The weight condition is needed only for its cost. -/
theorem prepare (hactive : A.Nonempty) (hfull : G.Feasible univ) :
    ∃ T, Run (graph G A hm o) (matching G A) none ∅ T ∧
      IsFactorCritical (graph G A hm o T) ∧ T.card + 1 ≤ Fintype.card (Point G A) ∧
      ∀ w : Point G A → ℝ, (∀ v, 0 ≤ w v) →
        (∀ S D R, ChargeSet (graph G A hm o S) (matching G A) none D R →
          2 ≤ ∑ v ∈ R, w v) →
        2 * (T.card : ℝ) ≤ ∑ v, w v :=
  flexibility (monotone G A hm o) (connected G A hm o ∅ hactive hfull)
    (matching_ok G A hm o ∅) (matching_card G A) (matching_misses_root G A)
    (supplies_edge G A hm o)

end MAP.Endpoint
