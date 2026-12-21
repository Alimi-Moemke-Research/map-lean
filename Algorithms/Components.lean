/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QueriesSpec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-!
# Connected components on encoded graphs

For an induced subgraph, start from each declared vertex in the given list.
At every iteration, scan the same list of distinct names in the same order.
Thus the reached set has bounded encoded length and two seeds in a common
component produce the same list. Remove duplicate rows at the end.
-/

@[expose] public section
namespace MAP.Backend

open Finset Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (G : Cslib.Complexity.Graph) (xs : List ℕ)

/-- Interpret a list of names on the declared vertex subtype. -/
def decodeNames : Finset {i // i ∈ G.vertices} :=
  univ.filter fun i => i.val ∈ xs

@[simp] theorem mem_decodeNames {u : {i // i ∈ G.vertices}} :
    u ∈ decodeNames G xs ↔ u.val ∈ xs := by
  simp [decodeNames]

/-- Remove repetitions and undeclared names, in declaration order. -/
def scopeNames : List ℕ :=
  G.distinctVertices.filter fun u => decide (u ∈ xs)

theorem mem_scopeNames {u : ℕ} :
    u ∈ scopeNames G xs ↔ u ∈ G.vertices ∧ u ∈ xs := by
  simp [scopeNames, Cslib.Complexity.Graph.mem_distinctVertices]

theorem scopeNames_nodup : (scopeNames G xs).Nodup :=
  G.nodup_distinctVertices.filter _

theorem scopeNames_length : (scopeNames G xs).length = (decodeNames G xs).card := by
  have hw : (scopeNames G xs).toFinset = (decodeNames G xs).image Subtype.val := by
    ext x
    rw [List.mem_toFinset, mem_scopeNames, mem_image]
    constructor
    · exact fun ⟨hv,hx⟩ => ⟨⟨x,hv⟩, (mem_decodeNames _ _).mpr hx, rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.property, (mem_decodeNames _ _).mp hu⟩
  rw [← List.toFinset_card_of_nodup (scopeNames_nodup G xs), hw,
    card_image_of_injective _ Subtype.val_injective]

/-- One step of neighborhood expansion inside the scope. -/
def grow (reached : List ℕ) : List ℕ :=
  (scopeNames G xs).filter fun v =>
    decide (v ∈ reached) || reached.any fun u => G.adjBool u v

/-- Component of an input name. The result is empty for an absent seed. -/
def componentFrom (seed : ℕ) : List ℕ :=
  (grow G xs)^[(scopeNames G xs).length]
    ((scopeNames G xs).filter fun i => decide (i = seed))

theorem grow_spec {reached : List ℕ} (h : reached.Sublist (scopeNames G xs)) :
    decodeNames G (grow G xs reached) =
      decodeNames G reached ∪ (decodeNames G reached).biUnion fun u =>
        (decodeNames G xs).filter fun v => G.induced.Adj u v := by
  ext v
  simp only [mem_decodeNames, grow, List.mem_filter, mem_scopeNames, v.property, true_and,
    Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
    Cslib.Complexity.Graph.adjBool_eq_true_iff, mem_union, mem_biUnion, mem_filter,
    Cslib.Complexity.Graph.induced_adj]
  constructor
  · rintro ⟨hv,hv' | ⟨u,hu,ha⟩⟩
    · exact Or.inl hv'
    · have hgu := ((mem_scopeNames _ _).mp (h.subset hu)).1
      exact Or.inr ⟨⟨u,hgu⟩, hu, hv, ha⟩
  · rintro (hv | ⟨u,hu,hv,ha⟩)
    · exact ⟨((mem_scopeNames _ _).mp (h.subset hv)).2, Or.inl hv⟩
    · exact ⟨hv, Or.inr ⟨u.val,hu,ha⟩⟩

theorem grow_iterate_spec (k : ℕ) {reached : List ℕ}
    (h : reached.Sublist (scopeNames G xs)) :
    decodeNames G ((grow G xs)^[k] reached) =
      iterInducedNbh G.induced (decodeNames G xs) k (decodeNames G reached) := by
  induction k generalizing reached with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (reached := grow G xs reached) List.filter_sublist,
      grow_spec G xs h, iterInducedNbh]

theorem componentFrom_spec (u : {i // i ∈ G.vertices}) (hu : u ∈ decodeNames G xs) :
    decodeNames G (componentFrom G xs u.val) =
      iterInducedNbh G.induced (decodeNames G xs) (decodeNames G xs).card {u} := by
  have hseed :
      decodeNames G ((scopeNames G xs).filter fun i => decide (i = u.val)) = {u} := by
    ext v
    simp only [mem_decodeNames, List.mem_filter, mem_scopeNames, v.property,
      true_and, decide_eq_true_eq, Subtype.val_inj, mem_singleton]
    exact ⟨fun h => h.2, by rintro rfl; exact ⟨(mem_decodeNames G xs).mp hu,rfl⟩⟩
  unfold componentFrom
  rw [grow_iterate_spec G xs _ List.filter_sublist, hseed, scopeNames_length]

/-- A list of rows, one per connected component. -/
def componentRows : List (List ℕ) :=
  let rows := (scopeNames G xs).map (componentFrom G xs)
  selectDistinct rows (List.replicate rows.length true)

theorem mem_componentRows {row : List ℕ} :
    row ∈ componentRows G xs ↔
      ∃ u : {i // i ∈ G.vertices}, u ∈ decodeNames G xs ∧ componentFrom G xs u.val = row := by
  unfold componentRows
  rw [mem_selectDistinct_replicate, List.mem_map]
  constructor
  · rintro ⟨i,hi,he⟩
    obtain ⟨hgi,hxi⟩ := (mem_scopeNames G xs).mp hi
    exact ⟨⟨i,hgi⟩, (mem_decodeNames G xs).mpr hxi, he⟩
  · rintro ⟨u,hu,he⟩
    exact ⟨u.val,(mem_scopeNames G xs).mpr ⟨u.property,(mem_decodeNames G xs).mp hu⟩,he⟩

/-- Each row uses the same canonical ordering of distinct names. -/
theorem componentRows_filter {row : List ℕ} (h : row ∈ componentRows G xs) :
    ∃ p, row = (scopeNames G xs).filter p := by
  obtain ⟨u,_,rfl⟩ := (mem_componentRows G xs).mp h
  unfold componentFrom
  cases (scopeNames G xs).length with
  | zero => exact ⟨_,rfl⟩
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact ⟨_,rfl⟩

theorem componentRows_nodup : (componentRows G xs).Nodup := nodup_selectDistinct _ _

theorem row_nodup {row : List ℕ} (h : row ∈ componentRows G xs) : row.Nodup := by
  obtain ⟨p,rfl⟩ := componentRows_filter G xs h
  exact (scopeNames_nodup G xs).filter _

theorem decode_row_inj {a b : List ℕ} (ha : a ∈ componentRows G xs)
    (hb : b ∈ componentRows G xs) (h : decodeNames G a = decodeNames G b) :
    a = b := by
  obtain ⟨p,rfl⟩ := componentRows_filter G xs ha
  obtain ⟨q,rfl⟩ := componentRows_filter G xs hb
  apply List.filter_congr
  intro i hi
  let v : {i // i ∈ G.vertices} := ⟨i, ((mem_scopeNames G xs).mp hi).1⟩
  have he := Finset.ext_iff.mp h v
  apply Bool.eq_iff_iff.mpr
  simpa only [mem_decodeNames, v, List.mem_filter, hi, true_and] using he

theorem componentRows_spec :
    (componentRows G xs).toFinset.image (decodeNames G) =
      inducedCompFinsets G.induced (decodeNames G xs) := by
  ext K
  rw [mem_image, inducedCompFinsets, mem_image]
  constructor
  · rintro ⟨row,hrow,rfl⟩
    obtain ⟨u,hu,rfl⟩ := (mem_componentRows G xs).mp (List.mem_toFinset.mp hrow)
    exact ⟨u,hu,(componentFrom_spec G xs u hu).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_, List.mem_toFinset.mpr ((mem_componentRows G xs).mpr ⟨u,hu,rfl⟩),
      componentFrom_spec G xs u hu⟩

/-- Counting rows is sound even on graphs with repeated vertex declarations. -/
theorem componentRows_length :
    (componentRows G xs).length = (inducedCompFinsets G.induced (decodeNames G xs)).card := by
  rw [← componentRows_spec, ← List.toFinset_card_of_nodup (componentRows_nodup G xs)]
  symm
  apply card_image_of_injOn
  intro a ha b hb
  exact decode_row_inj G xs (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)

/-- The components of the subgraph induced by exposable vertices. -/
def dComponents : List (List ℕ) := componentRows G (dNames G)

theorem decode_dNames : decodeNames G (dNames G) = gallaiD G.induced := by
  ext u
  exact (mem_decodeNames _ _).trans (mem_dNames G u)

theorem dComponents_spec :
    (dComponents G).toFinset.image (decodeNames G) =
      inducedCompFinsets G.induced (gallaiD G.induced) := by
  rw [dComponents, componentRows_spec, decode_dNames]

theorem dComponents_length :
    (dComponents G).length = (inducedCompFinsets G.induced (gallaiD G.induced)).card := by
  rw [dComponents, componentRows_length, decode_dNames]

/-- Specializing the query to all declared vertices computes all components. -/
theorem all_components_spec :
    (componentRows G G.vertices).toFinset.image (decodeNames G) =
      inducedCompFinsets G.induced univ := by
  have hall : decodeNames G G.vertices = univ :=
    eq_univ_of_forall fun v => (mem_decodeNames _ _).mpr v.property
  rw [componentRows_spec, hall]

theorem aNames_length : (aNames G).length = (gallaiA G.induced).card := by
  have he : (aNames G).toFinset = (gallaiA G.induced).image Subtype.val := by
    ext x
    rw [List.mem_toFinset, mem_image]
    constructor
    · intro h
      have hv := Cslib.Complexity.Graph.mem_distinctVertices.mp (List.mem_filter.mp h).1
      exact ⟨⟨x,hv⟩, (mem_aNames G ⟨x,hv⟩).mp h, rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact (mem_aNames G v).mpr hv
  rw [← List.toFinset_card_of_nodup (names_nodup G).2.1, he,
    card_image_of_injective _ Subtype.val_injective]

/-- Gallai–Edmonds counting identity on the actual output lengths. -/
theorem dComponents_count :
    2 * size G + (dComponents G).length = G.distinctVertices.length + (aNames G).length := by
  rw [dComponents_length, aNames_length, decomposition_count,
    Cslib.Complexity.Graph.length_distinctVertices, Cslib.Complexity.Graph.card_vertexSubtype]

/-! ## Native polynomial-time certificates -/

@[fun_prop] theorem scopeNames_polytime :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => scopeNames p.1 p.2)
      (encProd encGraph (encList encNat)) (encList encNat) := by
  unfold scopeNames
  fun_prop

theorem grow_polytime :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × List ℕ =>
      grow p.1.1 p.1.2 p.2)
      (encProd (encProd encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold grow
  fun_prop

theorem componentFrom_polytime :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
      componentFrom p.1.1 p.1.2 p.2)
      (encProd (encProd encGraph (encList encNat)) encNat) (encList encNat) := by
  have hs : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ =>
      scopeNames p.1.1 p.1.2)
      (encProd (encProd encGraph (encList encNat)) encNat) (encList encNat) := by fun_prop
  unfold componentFrom
  refine ComputableInPolyTime.iterateWith
    (par := fun p : (Cslib.Complexity.Graph × List ℕ) × ℕ => p.1)
    (step := fun p : Cslib.Complexity.Graph × List ℕ => grow p.1 p.2)
    (init := fun p => (scopeNames p.1.1 p.1.2).filter fun i => decide (i = p.2))
    (count := fun p => (scopeNames p.1.1 p.1.2).length)
    (by fun_prop) (by fun_prop) (by fun_prop) grow_polytime hs.polyBounded_length ?_
  intro p i _
  apply length_encList_sublist
  cases i with
  | zero => exact List.filter_sublist
  | succ i =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist

@[fun_prop] theorem componentRows_polytime :
    ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ => componentRows p.1 p.2)
      (encProd encGraph (encList encNat)) (encList (encList encNat)) := by
  have hr : ComputableInPolyTime (fun p : Cslib.Complexity.Graph × List ℕ =>
      (scopeNames p.1 p.2).map (componentFrom p.1 p.2))
      (encProd encGraph (encList encNat)) (encList (encList encNat)) :=
    ComputableInPolyTime.mapWithInput scopeNames_polytime componentFrom_polytime
  unfold componentRows
  apply (computableInPolyTime_selectDistinct (encList encNat)).comp
    (g := fun p : Cslib.Complexity.Graph × List ℕ =>
      let rows := (scopeNames p.1 p.2).map (componentFrom p.1 p.2)
      (rows,List.replicate rows.length true))
  have hlen := (ComputableInPolyTime.length (encList encNat)
    (encL := encList (encList encNat))).comp hr
  exact hr.prod (hlen.of_enc_eq fun _ => rfl)

theorem dComponents_polytime :
    ComputableInPolyTime dComponents encGraph (encList (encList encNat)) :=
  componentRows_polytime.comp (g := fun G => (G,dNames G))
    (ComputableInPolyTime.id'.prod dNames_polytime)

end MAP.Backend
