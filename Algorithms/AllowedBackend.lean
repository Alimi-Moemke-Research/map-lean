/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Incidence
public import MAP.Allowed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Polynomial-time selection of allowed component cuts (Lemma 3.1)

Isolate the distinguished vertex, remove its singleton component and
add the vertex to the separator. Search for a minimal set using the
external neighbourhoods in the original graph. The algorithm returns
the three parts of the decomposition and the minimal set. A further
filter selects the confined components, each of whose exits is allowed.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Separator MAP.Matching MAP.Gallai MAP.Backend.Separator
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (G : Cslib.Complexity.Graph)

/-- The separator includes the vertex isolated for the decomposition. -/
def barrierA (i : ℕ) : List ℕ :=
  scopeNames G (i :: aNames (isolate G [i]))

/-- The residual class keeps its original vertex names. -/
def barrierC (i : ℕ) : List ℕ := cNames (isolate G [i])

/-- Remove the singleton component produced by isolating i. -/
def barrierRows (i : ℕ) : List (List ℕ) :=
  (dComponents (isolate G [i])).filter fun r => decide (i ∉ r)

/-- Incidences are computed in G, including edges incident to i. -/
def barrierF (i : ℕ) : List ℕ :=
  solveRows G (barrierRows G i) (barrierA G i)

/-- The four lists represent A, C, the component family D, and F, respectively. -/
abbrev AllowedData := List ℕ × List ℕ × List (List ℕ) × List ℕ

def allowedDecomposition (i : ℕ) : AllowedData :=
  (barrierA G i, barrierC G i, barrierRows G i, barrierF G i)

/-- The rows confined to F, in the order inherited from the component search. -/
def allowedRows (i : ℕ) : List (List ℕ) :=
  confinedRows G (barrierRows G i) (barrierA G i) (barrierF G i)

/-- The union of the separator subset F and all components confined to F. -/
def allowedRegion (i : ℕ) : List ℕ :=
  scopeNames G (barrierF G i ++ (allowedRows G i).flatten)

theorem barrierRows_unique (i : ℕ) : UniqueRows G (barrierRows G i) :=
  uniqueRows_of_isolate G [i] (dNames (isolate G [i])) List.filter_sublist.subset

theorem barrierRows_nodup (i : ℕ) : (barrierRows G i).Nodup :=
  (componentRows_nodup (isolate G [i]) (dNames (isolate G [i]))).filter _

theorem allowedRows_sublist (i : ℕ) : (allowedRows G i).Sublist (barrierRows G i) :=
  confinedRows_sublist G _ _ _

theorem allowedRows_nodup (i : ℕ) : (allowedRows G i).Nodup :=
  (barrierRows_nodup G i).sublist (allowedRows_sublist G i)

variable (i : {j // j ∈ G.vertices})

theorem barrierA_spec :
    decodeNames G (barrierA G i) = insert i (gallaiA (isolate G [i.val]).induced) := by
  ext u
  rw [mem_decodeNames, barrierA, mem_scopeNames, and_iff_right u.property, List.mem_cons,
    Subtype.val_inj]
  erw [mem_insert]
  exact or_congr Iff.rfl (mem_aNames (isolate G [i.val]) u)

theorem barrierC_spec :
    decodeNames G (barrierC G i) = gallaiC (isolate G [i.val]).induced := by
  ext u
  exact (mem_decodeNames _ _).trans (mem_cNames (isolate G [i.val]) u)

/-- Filtering the list by membership of i erases exactly one decoded singleton. -/
theorem barrierRows_spec :
    let H := (isolate G [i.val]).induced
    decodeRows G (barrierRows G i) = (inducedCompFinsets H (gallaiD H)).erase {i} := by
  let H := (isolate G [i.val]).induced
  let T := inducedCompFinsets H (gallaiD H)
  have his : ∀ w, ¬ H.Adj i w := by
    intro w h
    exact ((isolate_adj G [i.val] i w).mp h).2.1 (List.mem_singleton_self _)
  have hsing : {i} ∈ T := component_of_isolated H his
  have he : decodeRows G (dComponents (isolate G [i.val])) = T :=
    dComponents_spec (isolate G [i.val])
  change decodeRows G (barrierRows G i) = T.erase {i}
  ext K
  rw [decodeRows, mem_image]
  erw [mem_erase]
  constructor
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨hr,hn⟩ := List.mem_filter.mp (List.mem_toFinset.mp hr)
    have hm : decodeNames G r ∈ T := by
      rw [← he]
      exact mem_image_of_mem _ (List.mem_toFinset.mpr hr)
    refine ⟨fun h => ?_,hm⟩
    have hm : i ∈ decodeNames G r := by rw [h]; exact mem_singleton_self i
    exact of_decide_eq_true hn ((mem_decodeNames G r).mp hm)
  · rintro ⟨hne,hK⟩
    have hn : i ∉ K := disjoint_right.mp (pairwise_components H _ hK hsing hne)
      (mem_singleton_self i)
    rw [← he] at hK
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hK
    exact ⟨r,List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_toFinset.mp hr,
      decide_eq_true (fun hi => hn ((mem_decodeNames G r).mpr hi))⟩),rfl⟩

private theorem barrier_congr {V : Type} [Fintype V] [DecidableEq V]
    {J H : SimpleGraph V} [DecidableRel J.Adj] [e : DecidableRel H.Adj] {v : V}
    (hi : v ∉ gallaiD J) (h : H = keep J (univ.erase v)) :
    Barrier J v (insert v (gallaiA H)) (gallaiC H)
      ((inducedCompFinsets H (gallaiD H)).erase {v}) := by
  subst H
  let d : DecidableRel (keep J (univ.erase v)).Adj := by clear e; infer_instance
  rw [Subsingleton.elim e d]
  exact barrier_of_nonexposable hi

theorem barrier_spec (hi : i ∉ gallaiD G.induced) :
    Barrier G.induced i (decodeNames G (barrierA G i)) (decodeNames G (barrierC G i))
      (decodeRows G (barrierRows G i)) := by
  rw [barrierA_spec, barrierC_spec, barrierRows_spec]
  exact barrier_congr (V := {j // j ∈ G.vertices}) (H := (isolate G [i.val]).induced)
    (e := Cslib.Complexity.Graph.instDecidableRelInducedAdj (isolate G [i.val])) hi
    (isolate_eq_keep G [i.val] (univ.erase i) (by intro w; simp [Subtype.val_inj]))

theorem barrierF_spec (conn : G.induced.Connected) (hi : i ∉ gallaiD G.induced) :
    decodeNames G (barrierF G i) ⊆ decodeNames G (barrierA G i) ∧
      Minimal (decodeRows G (barrierRows G i)) (neighborhood G.induced)
        (decodeNames G (barrierF G i)) := by
  have h := barrier_spec G i hi
  exact solveRows_spec G _ _ (barrierRows_unique G i) rfl rfl ⟨i,h.mem⟩ h.card_le
    (fun _ hK => h.neighbors_subset hK) (fun _ hK => h.neighbors_nonempty conn hK)

/-- The four computed lists satisfy the full conclusion of the structural
allowed-edge lemma. Each crossing edge has its own maximum matching. -/
theorem allowedDecomposition_spec (conn : G.induced.Connected) (hi : i ∉ gallaiD G.induced) :
    let data := allowedDecomposition G i
    let A := decodeNames G data.1
    let C := decodeNames G data.2.1
    let D := decodeRows G data.2.2.1
    let F := decodeNames G data.2.2.2
    Barrier G.induced i A C D ∧ (∀ L ∈ D, (neighborhood G.induced L).Nonempty) ∧
      F ⊆ A ∧ Minimal D (neighborhood G.induced) F ∧
      ∀ L ∈ confined D (neighborhood G.induced) F, ∀ v ∈ L, ∀ u ∉ L,
        G.induced.Adj u v → Allowed G.induced u v := by
  have h := barrier_spec G i hi
  obtain ⟨hF,hmin⟩ := barrierF_spec G i conn hi
  exact ⟨h,fun _ hL => h.neighbors_nonempty conn hL,hF,hmin,
    fun _ hL _ hv _ hu he => h.allowed hF hmin hL hv hu he⟩

theorem allowedRows_spec (hi : i ∉ gallaiD G.induced) :
    decodeRows G (allowedRows G i) =
      confined (decodeRows G (barrierRows G i)) (neighborhood G.induced)
        (decodeNames G (barrierF G i)) :=
  confinedRows_spec G _ _ (barrierRows_unique G i)
    (fun _ hK => (barrier_spec G i hi).neighbors_subset hK) _

/-- At least one row is returned, and the number of rows is at least
the number of vertices of the computed minimal set. -/
theorem allowedRows_length (conn : G.induced.Connected) (hi : i ∉ gallaiD G.induced) :
    0 < (barrierF G i).length ∧ (barrierF G i).length ≤ (allowedRows G i).length := by
  have h := (barrierF_spec G i conn hi).2
  rw [barrierF, solveRows_length, allowedRows,
    confinedRows_length G _ _ (barrierRows_unique G i)
      (fun _ hK => (barrier_spec G i hi).neighbors_subset hK) _ (barrierRows_nodup G i)]
  exact ⟨card_pos.mpr h.nonempty,h.large⟩

/-- For any exit from an actual output row the matching after deleting
its endpoints, augmented by the exit itself, is maximum. -/
theorem allowedRows_witness (conn : G.induced.Connected) (hi : i ∉ gallaiD G.induced)
    {r : List ℕ} (hr : r ∈ allowedRows G i) {u v : {j // j ∈ G.vertices}}
    (hv : v.val ∈ r) (hu : u.val ∉ r) (he : G.induced.Adj u v) :
    IsMaxEdgeMatching G.induced (insert s(u,v) (afterEdges G [u.val,v.val])) := by
  have hL : decodeNames G r ∈ decodeRows G (allowedRows G i) :=
    mem_image_of_mem _ (List.mem_toFinset.mpr hr)
  rw [allowedRows_spec G i hi] at hL
  have hal := (allowedDecomposition_spec G i conn hi).2.2.2.2 _ hL v
    ((mem_decodeNames G r).mpr hv) u (fun h => hu ((mem_decodeNames G r).mp h)) he
  exact allowedTest_witness G u v ((allowedTest_spec G u v).mpr hal)

/-- Vertex set for the first expansion in a recursive decomposition. -/
theorem allowedRegion_spec :
    decodeNames G (allowedRegion G i) =
      decodeNames G (barrierF G i) ∪ (decodeRows G (allowedRows G i)).biUnion id := by
  ext u
  simp only [mem_decodeNames, allowedRegion, mem_scopeNames, u.property, true_and,
    List.mem_append, List.mem_flatten, mem_union, decodeRows, mem_biUnion, mem_image,
    List.mem_toFinset, id_eq]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨r,hr,hu⟩
    exact ⟨_,⟨r,hr,rfl⟩,(mem_decodeNames G r).mpr hu⟩
  · rintro ⟨_,⟨r,hr,rfl⟩,hu⟩
    exact ⟨r,hr,(mem_decodeNames G r).mp hu⟩

section Time

attribute [local fun_prop] isolate_polytime dComponents_polytime

abbrev encAllowedData := encProd encNames (encProd encNames (encProd encRows encNames))

@[fun_prop] theorem barrierA_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => barrierA x.1 x.2)
      (encProd encGraph encNat) encNames := by
  unfold barrierA
  fun_prop

@[fun_prop] theorem barrierC_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => barrierC x.1 x.2)
      (encProd encGraph encNat) encNames := by
  unfold barrierC
  fun_prop

@[fun_prop] theorem barrierRows_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => barrierRows x.1 x.2)
      (encProd encGraph encNat) encRows := by
  unfold barrierRows
  fun_prop

@[fun_prop] theorem barrierF_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => barrierF x.1 x.2)
      (encProd encGraph encNat) encNames := by
  unfold barrierF
  exact solveRows_polytime.comp
    (g := fun x : Cslib.Complexity.Graph × ℕ =>
      ((x.1,barrierRows x.1 x.2),barrierA x.1 x.2))
    (((ComputableInPolyTime.fst encGraph encNat).prod barrierRows_polytime).prod barrierA_polytime)

@[fun_prop] theorem allowedDecomposition_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => allowedDecomposition x.1 x.2)
      (encProd encGraph encNat) encAllowedData :=
  barrierA_polytime.prod (barrierC_polytime.prod (barrierRows_polytime.prod barrierF_polytime))

@[fun_prop] theorem allowedRows_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => allowedRows x.1 x.2)
      (encProd encGraph encNat) encRows := by
  unfold allowedRows
  exact confinedRows_polytime.comp
    (g := fun x : Cslib.Complexity.Graph × ℕ =>
      (((x.1,barrierRows x.1 x.2),barrierA x.1 x.2),barrierF x.1 x.2))
    ((((ComputableInPolyTime.fst encGraph encNat).prod barrierRows_polytime).prod
      barrierA_polytime).prod barrierF_polytime)

@[fun_prop] theorem allowedRegion_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => allowedRegion x.1 x.2)
      (encProd encGraph encNat) encNames := by
  unfold allowedRegion
  fun_prop

end Time

end MAP.Backend
