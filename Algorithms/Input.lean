/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Components
public import MAP.Spec

/-!
# Binary input and output for labelled MAP

A row records a key followed by two vertex names. Keys are unique within
each table. Distinct keys can describe parallel edges. A vertex name
denotes one vertex regardless of how often it was declared.
-/

@[expose] public section
namespace MAP.Backend

open Finset Cslib.Complexity Turing.MultiTapeTM

abbrev Row := ℕ × ℕ × ℕ
abbrev Table := List Row
abbrev Input := List ℕ × Table × Table

abbrev encNames := encList encNat
abbrev encRow := encProd encNat (encProd encNat encNat)
abbrev encTable := encList encRow
abbrev encInput := encProd encNames (encProd encTable encTable)

abbrev Vtx (I : Input) := {v // v ∈ I.1}
abbrev Entry (t : Table) := {e // e ∈ t}

def ValidTable (vs : List ℕ) (t : Table) : Prop :=
  (t.map Prod.fst).Nodup ∧ ∀ e ∈ t, e.2.1 ∈ vs ∧ e.2.2 ∈ vs ∧ e.2.1 ≠ e.2.2

/-- Syntactic validity leaves free matching and cut feasibility to the
mathematical instance predicate. -/
def Valid (I : Input) : Prop := ValidTable I.1 I.2.1 ∧ ValidTable I.1 I.2.2

variable {vs : List ℕ} {t : Table}

theorem key_injective (h : ValidTable vs t) :
    Function.Injective (fun e : Entry t => e.val.1) :=
  fun e f hef => Subtype.ext ((List.nodup_map_iff_inj_on (h.1.of_map Prod.fst)).mp
    h.1 _ e.property _ f.property hef)

/-- The unordered endpoints of a table entry in the declared vertex type. -/
def endpoints (h : ValidTable vs t) (e : Entry t) : Sym2 {v // v ∈ vs} :=
  s(⟨e.val.2.1,(h.2 _ e.property).1⟩,⟨e.val.2.2,(h.2 _ e.property).2.1⟩)

theorem endpoints_loopless (h : ValidTable vs t) (e : Entry t) :
    ¬ (endpoints h e).IsDiag := by
  rw [endpoints,Sym2.mk_isDiag_iff]
  exact fun he => (h.2 _ e.property).2.2 (congrArg Subtype.val he)

@[simp] theorem mem_endpoints (h : ValidTable vs t) (e : Entry t) (v : {v // v ∈ vs}) :
    v ∈ endpoints h e ↔ v.val = e.val.2.1 ∨ v.val = e.val.2.2 := by
  simp only [endpoints,Sym2.mem_iff,Subtype.ext_iff]

def network (I : Input) (h : Valid I) :
    Network (Vtx I) (Entry I.2.1) (Entry I.2.2) where
  free := endpoints h.1
  paid := endpoints h.2
  free_loopless := endpoints_loopless h.1
  paid_loopless := endpoints_loopless h.2

@[simp] theorem map_free (I : Input) (h : Valid I) (e : Entry I.2.1) :
    ((network I h).free e).map Subtype.val = s(e.val.2.1,e.val.2.2) := rfl

@[simp] theorem map_paid (I : Input) (h : Valid I) (e : Entry I.2.2) :
    ((network I h).paid e).map Subtype.val = s(e.val.2.1,e.val.2.2) := rfl

/-- Select paid or free labels by their table keys. -/
def selection (t : Table) (xs : List ℕ) : Finset (Entry t) :=
  univ.filter (fun e => e.val.1 ∈ xs)

@[simp] theorem mem_selection (t : Table) (xs : List ℕ) {e : Entry t} :
    e ∈ selection t xs ↔ e.val.1 ∈ xs := by
  simp [selection]

/-- A solver is total and polynomial on all encoded inputs. Its mathematical
guarantee applies to valid instances, and its output lists distinct paid keys. -/
def PolySolver (solve : Input → List ℕ) : Prop :=
  ComputableInPolyTime solve encInput encNames ∧
  ∀ (I : Input) (h : Valid I), (network I h).IsInstance →
    (solve I).Nodup ∧ (∀ k ∈ solve I, k ∈ I.2.2.map Prod.fst) ∧
      (network I h).GoodOutput (selection I.2.2 (solve I))


/-! ## Keys and selected labels -/

theorem key_mem (e : Entry t) : e.val.1 ∈ t.map Prod.fst :=
  List.mem_map.mpr ⟨_,e.property,rfl⟩

theorem mem_keys_iff {k : ℕ} : k ∈ t.map Prod.fst ↔ ∃ e : Entry t, e.val.1 = k := by
  constructor
  · intro hk
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
    exact ⟨⟨r,hr⟩,rfl⟩
  · rintro ⟨e,rfl⟩
    exact key_mem e

@[simp] theorem selection_all (t : Table) : selection t (t.map Prod.fst) = univ :=
  eq_univ_of_forall (fun e => (mem_selection _ _).mpr (key_mem e))

theorem selection_append (t : Table) (xs ys : List ℕ) :
    selection t (xs ++ ys) = selection t xs ∪ selection t ys := by
  ext
  simp

/-- An output listing declared keys is recovered by taking the keys
of its decoded labels. -/
theorem selection_image {xs : List ℕ} (h : ∀ k ∈ xs, k ∈ t.map Prod.fst) :
    (selection t xs).image (fun e => e.val.1) = xs.toFinset := by
  ext k
  rw [mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨e,he,rfl⟩
    exact (mem_selection _ _).mp he
  · intro hk
    obtain ⟨e,rfl⟩ := mem_keys_iff.mp (h k hk)
    exact ⟨e,(mem_selection _ _).mpr hk,rfl⟩

theorem selection_card (ht : ValidTable vs t) {xs : List ℕ} (hn : xs.Nodup)
    (h : ∀ k ∈ xs, k ∈ t.map Prod.fst) : (selection t xs).card = xs.length := by
  rw [← card_image_of_injective _ (key_injective ht),selection_image h,
    List.toFinset_card_of_nodup hn]

/-- Every subset of labels can be named without repetitions. -/
theorem selection_surjective (ht : ValidTable vs t) (P : Finset (Entry t)) :
    ∃ xs : List ℕ, xs.Nodup ∧ (∀ k ∈ xs, k ∈ t.map Prod.fst) ∧ selection t xs = P := by
  refine ⟨P.toList.map (fun e => e.val.1),P.nodup_toList.map (key_injective ht),?_,?_⟩
  · intro k hk
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hk
    exact key_mem e
  · ext e
    rw [mem_selection,List.mem_map]
    constructor
    · rintro ⟨f,hf,he⟩
      exact key_injective ht he ▸ mem_toList.mp hf
    exact fun h => ⟨e,mem_toList.mpr h,rfl⟩

/-! ## Representation of arbitrary finite networks -/

private noncomputable def listing {X Y : Type} [Fintype X] (g : X → Y)
    (hg : Function.Injective g) : X ≃ {y // y ∈ univ.toList.map g} :=
  Equiv.ofBijective (fun x => ⟨g x,List.mem_map.mpr ⟨x,mem_toList.mpr (mem_univ _),rfl⟩⟩) (by
    constructor
    · intro a b h
      exact hg (congrArg Subtype.val h)
    · intro y
      obtain ⟨a,_,ha⟩ := List.mem_map.mp y.property
      exact ⟨a,Subtype.ext ha⟩)

private noncomputable def number (X : Type) [Fintype X] : X ↪ ℕ :=
  ⟨fun x => (Fintype.equivFin X x).val, Fin.val_injective.comp (Fintype.equivFin X).injective⟩

private theorem table_representation {V L : Type} [Fintype L]
    (v : V ≃ {i // i ∈ vs}) (ends : L → Sym2 V) (hne : ∀ i, ¬ (ends i).IsDiag) :
    ∃ (t : Table) (h : ValidTable vs t) (l : L ≃ Entry t),
      ∀ a, endpoints h (l a) = (ends a).map v := by
  have hex (i : L) : ∃ x y, ends i = s(x,y) := by
    obtain ⟨x,y⟩ := ends i
    exact ⟨x,y,rfl⟩
  choose x y hxy using hex
  let row : L → Row := fun i => (number L i,(v (x i)).val,(v (y i)).val)
  have hr : Function.Injective row := fun _ _ he => (number L).injective (congrArg Prod.fst he)
  let t := univ.toList.map row
  have h : ValidTable vs t := by
    constructor
    · unfold t
      rw [List.map_map]
      exact (nodup_toList _).map (number L).injective
    intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    refine ⟨(v (x i)).property,(v (y i)).property,?_⟩
    intro hi
    have h' : x i = y i := v.injective (Subtype.ext hi)
    exact hne i (by rw [hxy,Sym2.mk_isDiag_iff]; exact h')
  refine ⟨t,h,listing row hr,?_⟩
  intro i
  rw [hxy,Sym2.map_mk]
  rfl

/-- Renumbering the vertices and, independently, both families of
labels represents every finite network, preserving all endpoints.
This is a statement of expressiveness. No enumeration of arbitrary
finite types is used by the encoded algorithm. -/
theorem network_representable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    (G : Network V F E) :
    ∃ (I : Input) (h : Valid I) (v : V ≃ Vtx I)
      (f : F ≃ Entry I.2.1) (e : E ≃ Entry I.2.2),
      (∀ a, (network I h).free (f a) = (G.free a).map v) ∧
      (∀ a, (network I h).paid (e a) = (G.paid a).map v) := by
  let v := listing (number V) (number V).injective
  obtain ⟨ft,hf,f,ef⟩ := table_representation v G.free G.free_loopless
  obtain ⟨pt,hp,e,ep⟩ := table_representation v G.paid G.paid_loopless
  exact ⟨(univ.toList.map (number V),ft,pt),⟨hf,hp⟩,v,f,e,ef,ep⟩

/-! ## Transfer to the original labels -/

open Cslib.Multigraph Cslib.WeightedCut

private theorem map_inverse {X Y : Type} (e : X ≃ Y) (T : Finset Y) :
    (T.map e.symm.toEmbedding).map e.toEmbedding = T := by
  ext
  simp only [mem_map_equiv,Equiv.symm_symm,Equiv.apply_symm_apply]

private theorem map_cut {V W L K : Type} [Fintype V] [Fintype W] [Fintype L] [Fintype K]
    [DecidableEq V] [DecidableEq W] (v : V ≃ W) (l : L ≃ K)
    {src : L → Sym2 V} {dst : K → Sym2 W}
    (h : ∀ a, dst (l a) = (src a).map v) (S : Finset V) :
    edgeCut dst (S.map v.toEmbedding) = (edgeCut src S).map l.toEmbedding := by
  ext b
  obtain ⟨a,rfl⟩ := l.surjective b
  rw [mem_map_equiv,l.symm_apply_apply,mem_edgeCut,mem_edgeCut]
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    obtain ⟨u,rfl⟩ := v.surjective x
    obtain ⟨w,rfl⟩ := v.surjective y
    rw [mem_map_equiv,v.symm_apply_apply] at hx
    rw [mem_compl,mem_map_equiv,v.symm_apply_apply] at hy
    rw [h] at he
    exact ⟨u,hx,w,mem_compl.mpr hy,v.toEmbedding.sym2Map.injective he⟩
  · rintro ⟨u,hu,w,hw,he⟩
    refine ⟨v u,mem_map.mpr ⟨u,hu,rfl⟩,v w,?_,?_⟩
    · rwa [mem_compl,mem_map_equiv,v.symm_apply_apply,← mem_compl]
    rw [h,he,Sym2.map_mk]

private theorem map_nontrivial {V W : Type} [Fintype V] [Fintype W] (v : V ≃ W)
    {S : Finset V} (h : IsNonTrivialCut S) : IsNonTrivialCut (S.map v.toEmbedding) := by
  rwa [isNonTrivialCut_iff_card,card_map,← Fintype.card_congr v,← isNonTrivialCut_iff_card]

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V F E} {I : Input} {h : Valid I}
    (v : V ≃ Vtx I) (f : F ≃ Entry I.2.1) (e : E ≃ Entry I.2.2)
    (hf : ∀ a, (network I h).free (f a) = (G.free a).map v)
    (he : ∀ a, (network I h).paid (e a) = (G.paid a).map v)

include hf he in
/-- Each endpoint-preserving numbering of a MAP instance is again an instance. -/
theorem network_instance (hg : G.IsInstance) : (network I h).IsInstance := by
  refine ⟨by rw [← Fintype.card_congr v]; exact hg.1, ?_, ?_⟩
  · intro x
    obtain ⟨u,rfl⟩ := v.surjective x
    refine le_trans (le_of_eq ?_) (hg.2.1 u)
    symm
    refine card_equiv f ?_
    intro a
    rw [mem_incidence,mem_incidence,hf,Sym2.isDiag_map v.injective,Sym2.mem_map]
    exact and_congr_left' ⟨fun h => ⟨u,h,rfl⟩,by
      rintro ⟨w,hw,hwu⟩
      exact v.injective hwu ▸ hw⟩
  · intro T hT
    have hc := hg.2.2 _ (map_nontrivial v.symm hT)
    rw [← map_inverse v T,map_cut v f hf,map_cut v e he,card_map,inter_univ,card_map]
    rwa [inter_univ] at hc

include hf he in
/-- The selected paid keys of a polynomial solver decode to a good
output on the original instance, with the original LP variables. -/
theorem PolySolver.decode {solve : Input → List ℕ} (hs : PolySolver solve) (hg : G.IsInstance) :
    G.GoodOutput ((selection I.2.2 (solve I)).map e.symm.toEmbedding) := by
  have hp := (hs.2 I h (network_instance v f e hf he hg)).2.2
  constructor
  · intro S hS
    have hc := hp.1 _ (map_nontrivial v hS)
    rw [map_cut v f hf,map_cut v e he,card_map,← map_inverse e (selection _ _),
      ← map_inter,card_map] at hc
    exact hc
  · intro x hx
    have hx' : (network I h).LPFeasible (fun i => x (e.symm i)) := by
      refine ⟨fun i => hx.1 _,?_⟩
      intro T hT
      rw [← map_inverse v T,map_cut v f hf,map_cut v e he,card_map,sum_map]
      simpa only [Equiv.coe_toEmbedding,Equiv.symm_apply_apply] using
        hx.2 _ (map_nontrivial v.symm hT)
    have hcost := hp.2 _ hx'
    rw [card_map]
    rwa [Equiv.sum_comp e.symm x] at hcost

end MAP.Backend
