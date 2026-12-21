/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ExpansionBackend
public import MAP.Attach

/-!
# Joining the inner and outer lists of representatives

The first positions are the inner representatives, in their original
order. The remaining positions enumerate the outer representatives
except for the exposed root. Their names are prescribed by a function
of the original position, so equal names never identify positions.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai

section

variable (G : Cslib.Complexity.Graph) (xs ys : List ℕ) (r : ℕ) (f : ℕ → ℕ)

abbrev TwinVertex := {i // i ∈ (twinGraph G xs).vertices}

def joinIndices := (List.range ys.length).filter fun i => decide (i ≠ r)

@[simp] theorem mem_joinIndices {i : ℕ} :
    i ∈ joinIndices ys r ↔ i < ys.length ∧ i ≠ r := by
  simp [joinIndices]

def joinNames : List ℕ := xs ++ (joinIndices ys r).map f

theorem joinNames_length (hr : r ∈ List.range ys.length) :
    (joinNames xs ys r f).length = xs.length + (ys.length - 1) := by
  have he : joinIndices ys r = (List.range ys.length).erase r := by
    rw [List.nodup_range.erase_eq_filter]
    unfold joinIndices
    congr 1
  rw [joinNames,List.length_append,List.length_map,he,List.length_erase_of_mem hr,
    List.length_range]

theorem nameAt_joinNames_left {i : ℕ} (hi : i < xs.length) :
    nameAt (joinNames xs ys r f) i = nameAt xs i := by
  rw [nameAt,joinNames,List.getElem?_append_left hi]
  rfl

theorem nameAt_joinNames_right {i : ℕ} (hi : i ∈ joinIndices ys r) :
    nameAt (joinNames xs ys r f) (xs.length + (joinIndices ys r).idxOf i) = f i := by
  rw [nameAt,joinNames,List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hi),List.getElem_idxOf]
  rfl

/-- Inclusion of the positions occupied by the inner list. -/
def joinInclusion : TwinVertex G xs ↪ TwinVertex G (joinNames xs ys r f) where
  toFun i := ⟨i.val,(twinGraph_vertex _ _).mpr (by
    rw [joinNames,List.length_append]
    exact Nat.lt_of_lt_of_le ((twinGraph_vertex _ _).mp i.property) (Nat.le_add_right ..))⟩
  inj' := by
    intro i j h
    have he := congrArg Subtype.val h
    exact Subtype.ext he

def joinInner : Finset (TwinVertex G (joinNames xs ys r f)) :=
  univ.map (joinInclusion G xs ys r f)

@[simp] theorem mem_joinInner {i : TwinVertex G (joinNames xs ys r f)} :
    i ∈ joinInner G xs ys r f ↔ i.val < xs.length := by
  rw [joinInner,mem_map]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact (twinGraph_vertex G xs).mp j.property
  · intro hi
    exact ⟨⟨i.val,(twinGraph_vertex G xs).mpr hi⟩,mem_univ _,rfl⟩

theorem joinInner_names :
    (joinInner G xs ys r f).image (fun i => nameAt (joinNames xs ys r f) i.val) =
      xs.toFinset := by
  ext v
  rw [mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have h := (mem_joinInner _ _ _ _ _).mp hi
    rw [nameAt_joinNames_left _ _ _ _ h,nameAt,List.getElem?_eq_getElem h]
    exact List.getElem_mem h
  · intro hv
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hv
    let j : TwinVertex G xs := ⟨i,(twinGraph_vertex G xs).mpr hi⟩
    refine ⟨joinInclusion G xs ys r f j,(mem_map' _).mpr (mem_univ _),?_⟩
    change nameAt (joinNames xs ys r f) i = _
    rw [nameAt_joinNames_left _ _ _ _ hi,nameAt,List.getElem?_eq_getElem hi]
    rfl

theorem joinInner_critical (hc : IsFactorCritical (twinGraph G xs).induced) :
    IsFactorCritical ((twinGraph G (joinNames xs ys r f)).induced.induce
      (↑(joinInner G xs ys r f) : Set (TwinVertex G (joinNames xs ys r f)))) := by
  let e := joinInclusion G xs ys r f
  have hname (v : TwinVertex G xs) :
      nameAt (joinNames xs ys r f) (e v).val = nameAt xs v.val :=
    nameAt_joinNames_left _ _ _ _ ((twinGraph_vertex G xs).mp v.property)
  have he (v w : TwinVertex G xs) : (twinGraph G xs).induced.Adj v w ↔
      (twinGraph G (joinNames xs ys r f)).induced.Adj (e v) (e w) := by
    rw [twinGraph_adj,twinGraph_adj,hname,hname,e.injective.ne_iff]
  obtain ⟨⟨v⟩,hdel⟩ := (factorCritical_iff _).mp hc
  refine (factorCritical_induce_iff _ _).mpr ⟨⟨e v,(mem_map' _).mpr (mem_univ _)⟩,?_⟩
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_map.mp hu
  rw [joinInner,← map_erase]
  exact (exists_matching_map_iff e he _).mp (hdel i)

end

variable (G : Cslib.Complexity.Graph) (xs : List ℕ)
    {G' : Cslib.Complexity.Graph} {ys : List ℕ}
    (r : TwinVertex G' ys) (f : ℕ → ℕ) (hx : xs ≠ [])

private theorem index_mem {i : TwinVertex G' ys} (hi : i ≠ r) :
    i.val ∈ joinIndices ys r.val :=
  (mem_joinIndices _ _).mpr ⟨(twinGraph_vertex G' ys).mp i.property,mt Subtype.ext hi⟩

/-- Position of each outer vertex in the joined list. The argument at
the exposed root is unused, so we choose position zero there. -/
def joinOuter (i : TwinVertex G' ys) : TwinVertex G (joinNames xs ys r.val f) :=
  if hi : i = r then
    ⟨0,(twinGraph_vertex _ _).mpr (by
      rw [joinNames,List.length_append]
      exact Nat.lt_of_lt_of_le (List.length_pos_iff.mpr hx) (Nat.le_add_right ..))⟩
  else
    ⟨xs.length + (joinIndices ys r.val).idxOf i.val,(twinGraph_vertex _ _).mpr (by
      rw [joinNames,List.length_append,List.length_map]
      exact Nat.add_lt_add_left (List.idxOf_lt_length_of_mem (index_mem r hi)) _)⟩

theorem joinOuter_val {i : TwinVertex G' ys} (hi : i ≠ r) :
    (joinOuter G xs r f hx i).val = xs.length + (joinIndices ys r.val).idxOf i.val := by
  rw [joinOuter,dite_eq_right hi]

theorem joinOuter_name (i : TwinVertex G' ys) (hi : i ≠ r) :
    nameAt (joinNames xs ys r.val f) (joinOuter G xs r f hx i).val = f i.val := by
  rw [joinOuter_val G xs r f hx hi]
  exact nameAt_joinNames_right _ _ _ _ (index_mem r hi)

theorem joinOuter_inj (i j : TwinVertex G' ys) (hi : i ≠ r) (hj : j ≠ r)
    (he : joinOuter G xs r f hx i = joinOuter G xs r f hx j) : i = j := by
  have h := congrArg Subtype.val he
  rw [joinOuter_val _ _ _ _ _ hi,joinOuter_val _ _ _ _ _ hj] at h
  exact Subtype.ext ((List.idxOf_inj (index_mem r hi)).mp (Nat.add_left_cancel h))

theorem joinOuter_out (i : TwinVertex G' ys) (hi : i ≠ r) :
    joinOuter G xs r f hx i ∉ joinInner G xs ys r.val f := by
  rw [mem_joinInner,joinOuter_val _ _ _ _ _ hi]
  exact Nat.not_lt_of_ge (Nat.le_add_right ..)

theorem joinOuter_surj (t : TwinVertex G (joinNames xs ys r.val f))
    (ht : t ∉ joinInner G xs ys r.val f) :
    ∃ i ≠ r, joinOuter G xs r f hx i = t := by
  rw [mem_joinInner] at ht
  have hlen := (twinGraph_vertex G (joinNames xs ys r.val f)).mp t.property
  simp only [joinNames,List.length_append,List.length_map] at hlen
  let L := joinIndices ys r.val
  let k := t.val - xs.length
  have hk : k < L.length := by
    change t.val - xs.length < (joinIndices ys r.val).length
    omega
  have hn : L.Nodup := List.nodup_range.filter _
  obtain ⟨hi,hi'⟩ := (mem_joinIndices ys r.val).mp (List.getElem_mem hk)
  let i : TwinVertex G' ys := ⟨L[k],(twinGraph_vertex G' ys).mpr hi⟩
  have hir : i ≠ r := fun h => hi' (congrArg Subtype.val h)
  refine ⟨i,hir,Subtype.ext ?_⟩
  rw [joinOuter_val _ _ _ _ _ hir]
  change xs.length + L.idxOf L[k] = t.val
  rw [hn.idxOf_getElem k hk]
  exact Nat.add_sub_of_le (Nat.le_of_not_lt ht)

/-- Apply the fixed-pairing lift to the list construction. The only
requirements on f concern nonroot positions. -/
theorem joinNames_critical {M : Finset (Sym2 (TwinVertex G' ys))} {b : ℕ}
    (hc : IsFactorCritical (twinGraph G' ys).induced)
    (hm : IsEdgeMatching (twinGraph G' ys).induced M) (hcov : matchedFinset M = univ.erase r)
    (hj : IsFactorCritical (twinGraph G xs).induced)
    (hb : b ∈ xs) (hr : nameAt ys r.val = b)
    (hq : ∀ i j : TwinVertex G' ys, (twinGraph G' ys).induced.Adj i j →
      nameAt ys i.val = nameAt ys j.val ∨ G.toSimpleGraph.Adj (nameAt ys i.val) (nameAt ys j.val) ∨
      (nameAt ys i.val = b ∧ ∃ v ∈ xs, G.toSimpleGraph.Adj v (nameAt ys j.val)) ∨
      (nameAt ys j.val = b ∧ ∃ v ∈ xs, G.toSimpleGraph.Adj v (nameAt ys i.val)))
    (hkeep : ∀ i : TwinVertex G' ys, i ≠ r → nameAt ys i.val ≠ b → f i.val = nameAt ys i.val)
    (hmark : ∀ i j : TwinVertex G' ys, i ≠ r → nameAt ys i.val = b → s(i,j) ∈ M →
      f i.val ∈ xs ∧ ((nameAt ys j.val = b ∧ f i.val = b) ∨
        (nameAt ys j.val ≠ b ∧ G.toSimpleGraph.Adj (f i.val) (nameAt ys j.val)))) :
    IsFactorCritical (twinGraph G (joinNames xs ys r.val f)).induced := by
  have hx : xs ≠ [] := List.ne_nil_of_mem hb
  refine Twins.factorCritical_attach (q := fun i => nameAt ys i.val)
    (π := fun t => nameAt (joinNames xs ys r.val f) t.val) (p := joinOuter G xs r f hx)
    hc hm hcov (List.mem_toFinset.mpr hb) hr ?_ (twinGraph_adj G _)
    (joinInner_critical G xs ys r.val f hj) (joinInner_names G xs ys r.val f)
    (joinOuter_inj G xs r f hx) (joinOuter_out G xs r f hx) (joinOuter_surj G xs r f hx) ?_ ?_
  · simpa only [List.mem_toFinset] using hq
  · intro i hi h
    exact (joinOuter_name G xs r f hx i hi).trans (hkeep i hi h)
  · intro i j hi h he
    simpa only [joinOuter_name G xs r f hx i hi,List.mem_toFinset] using hmark i j hi h he

end MAP.Backend
