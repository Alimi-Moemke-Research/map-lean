/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WeightedData
public import MAP.EvenCuts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Tauto

/-!
# Binary weights on labelled rows

Weights are looked up by key. Each table row contributes exactly once
to a cut sum, even when replacing keys by capacities creates identical
weighted rows. The correspondence holds for every threshold.
-/

@[expose] public section
namespace MAP.Backend.WCut

open Finset MAP.EvenCuts Cslib.Multigraph Cslib.WeightedCut
open Cslib.Complexity Turing.MultiTapeTM

abbrev Weights := List (ℕ × ℕ)
abbrev encWeights := encList (encProd encNat encNat)

/-- Use the first weight at a key, or zero when it is absent. -/
def lookupW (W : Weights) (i : ℕ) : ℕ :=
  ((W.filter fun r => decide (r.1 = i)).map Prod.snd).headD 0

def asGraph (vs : List ℕ) (t : Table) (W : Weights) : WGraph :=
  (vs,t.map fun e => (lookupW W e.1,e.2))

@[fun_prop] theorem lookupW_polytime :
    ComputableInPolyTime (fun x : Weights × ℕ => lookupW x.1 x.2)
      (encProd encWeights encNat) encNat := by
  unfold lookupW
  fun_prop

@[fun_prop] theorem asGraph_polytime :
    ComputableInPolyTime (fun x : (List ℕ × Table) × Weights => asGraph x.1.1 x.1.2 x.2)
      (encProd (encProd encNames encTable) encWeights) encWGraph := by
  unfold asGraph
  fun_prop

variable {vs : List ℕ} {t : Table} (h : ValidTable vs t)

include h in
theorem asGraph_wellFormed (W : Weights) : WellFormed (asGraph vs t W) := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact ⟨(h.2 r hr).1,(h.2 r hr).2.1⟩

private theorem headD_unique {xs : List ℕ} {i : ℕ} (hm : i ∈ xs)
    (hu : ∀ j ∈ xs, j = i) : xs.headD 0 = i := by
  cases xs with
  | nil => contradiction
  | cons _ _ => exact hu _ List.mem_cons_self

include h in
/-- Encode any assignment of natural capacities to the distinct row labels. -/
theorem weights_representable (w : Entry t → ℕ) :
    ∃ W : Weights, (fun e : Entry t => lookupW W e.val.1) = w := by
  refine ⟨(univ : Finset (Entry t)).toList.map (fun e => (e.val.1,w e)),?_⟩
  funext e
  apply headD_unique
  · exact List.mem_map.mpr ⟨(e.val.1,w e),List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨e,mem_toList.mpr (mem_univ _),rfl⟩,decide_eq_true rfl⟩,rfl⟩
  · intro j hj
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hj
    obtain ⟨hr,he⟩ := List.mem_filter.mp hr
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hr
    exact congrArg w (key_injective h (of_decide_eq_true he))

private theorem table_rows (t : Table) :
    t.toFinset = (univ : Finset (Entry t)).image Subtype.val := by
  ext r
  rw [List.mem_toFinset,mem_image]
  constructor
  · exact fun hr => ⟨⟨r,hr⟩,mem_univ _,rfl⟩
  · rintro ⟨e,_,rfl⟩
    exact e.property

variable {S : Finset ℕ} {T : Finset {v // v ∈ vs}}

private theorem crosses_entry (hv : ∀ v : {v // v ∈ vs}, v.val ∈ S ↔ v ∈ T) (e : Entry t) :
    (¬ (e.val.2.1 ∈ S ↔ e.val.2.2 ∈ S)) ↔ e ∈ edgeCut (endpoints h) T := by
  let a : {v // v ∈ vs} := ⟨e.val.2.1,(h.2 _ e.property).1⟩
  let b : {v // v ∈ vs} := ⟨e.val.2.2,(h.2 _ e.property).2.1⟩
  have he : endpoints h e = s(a,b) := rfl
  change (¬ (a.val ∈ S ↔ b.val ∈ S)) ↔ _
  rw [hv,hv,mem_cut_of_eq he]
  tauto

/-- Count the original rows before projecting to weighted endpoint triples. -/
theorem asGraph_capacity (W : Weights) (hv : ∀ v : {v // v ∈ vs}, v.val ∈ S ↔ v ∈ T) :
    capacity (asGraph vs t W).2 S = cap (endpoints h) (fun e => lookupW W e.val.1) T := by
  rw [capacity,asGraph]
  simp only [List.map_map,Function.comp_def]
  rw [← List.sum_toFinset _ (h.1.of_map Prod.fst),table_rows,
    sum_image Subtype.val_injective.injOn,cap]
  simp_rw [crosses_entry h hv]
  rw [sum_ite_mem,univ_inter]

private theorem nontrivial_iff (hs : S ⊆ vs.toFinset)
    (hv : ∀ v : {v // v ∈ vs}, v.val ∈ S ↔ v ∈ T) :
    S.Nonempty ∧ S ⊂ vs.toFinset ↔ IsNonTrivialCut T := by
  constructor
  · rintro ⟨⟨i,hi⟩,hp⟩
    refine ⟨⟨⟨i,List.mem_toFinset.mp (hs hi)⟩,(hv _).mp hi⟩,fun ht => hp.2 ?_⟩
    intro j hj
    exact (hv ⟨j,List.mem_toFinset.mp hj⟩).mpr (ht.symm ▸ mem_univ _)
  · rintro ⟨⟨v,hv'⟩,hp⟩
    exact ⟨⟨v.val,(hv v).mpr hv'⟩,hs,fun hsub => hp (eq_univ_of_forall fun u =>
      (hv u).mp (hsub (List.mem_toFinset.mpr u.property)))⟩

/-- Cut requirements agree for any vertex declaration list, including
an empty list and a list with repeated names. -/
theorem asGraph_safe (W : Weights) (k : ℕ) :
    SafeAt (asGraph vs t W) k ↔ Safe (endpoints h) (fun e => lookupW W e.val.1) k := by
  constructor
  · intro hs T ht
    let S := T.image Subtype.val
    have hsub : S ⊆ vs.toFinset := by
      intro i hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hi
      exact List.mem_toFinset.mpr v.property
    have hv (v : {v // v ∈ vs}) : v.val ∈ S ↔ v ∈ T := by
      constructor
      · intro hv'
        obtain ⟨u,hu,huv⟩ := mem_image.mp hv'
        exact (Subtype.ext huv : u = v) ▸ hu
      exact fun hv' => mem_image_of_mem _ hv'
    obtain ⟨hn,hp⟩ := (nontrivial_iff hsub hv).mpr ht
    rw [← asGraph_capacity h W hv]
    exact hs S hn hp
  · intro hs S hn hp
    let T := (univ : Finset {v // v ∈ vs}).filter fun v => v.val ∈ S
    have hv (v : {v // v ∈ vs}) : v.val ∈ S ↔ v ∈ T := by simp [T]
    rw [asGraph_capacity h W hv]
    exact hs T ((nontrivial_iff hp.1 hv).mp ⟨hn,hp⟩)

end MAP.Backend.WCut
