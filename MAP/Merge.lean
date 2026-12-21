/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Contraction

/-!
# Contracting a collection of whole blocks

The contracted vertex is unmatched. Every free label outside the
collection keeps both of its endpoints, and each other free label
becomes a loop and is removed.
-/

@[expose] public section
namespace MAP.Network

open Finset MAP.Contraction Cslib.Multigraph

variable {V F E : Type} [Fintype F] [DecidableEq V] [DecidableEq F]
    (G : Network V F E) (hm : G.FreeMatching) (C : Finset G.Block)

/-- Collapse C to a new vertex while retaining the other original vertices. -/
def merge (v : V) : Option {v : V // G.blockOf hm v ∉ C} :=
  if h : G.blockOf hm v ∈ C then none else some ⟨v,h⟩

@[simp] theorem merge_none {v : V} :
    G.merge hm C v = none ↔ G.blockOf hm v ∈ C := by
  unfold merge
  split <;> simp_all

@[simp] theorem merge_some {v : V} {u : {v : V // G.blockOf hm v ∉ C}} :
    G.merge hm C v = some u ↔ v = u.val := by
  unfold merge
  split
  next h => exact iff_of_false (by simp) (fun he => u.property (he ▸ h))
  simp [Subtype.ext_iff]

theorem merge_surjective (hne : C.Nonempty) : Function.Surjective (G.merge hm C) := by
  rintro (_|u)
  · obtain ⟨b,hb⟩ := hne
    obtain ⟨v,hv⟩ := G.blockOf_surjective hm b
    exact ⟨v,(G.merge_none hm C).mpr (hv.symm ▸ hb)⟩
  exact ⟨u.val,(G.merge_some hm C).mpr rfl⟩

theorem merge_free_diag (f : F) :
    ((G.free f).map (G.merge hm C)).IsDiag ↔ Sum.inl f ∈ C := by
  obtain ⟨a,b,hab⟩ : ∃ a b, G.free f = s(a,b) := by
    obtain ⟨a,b⟩ := G.free f
    exact ⟨a,b,rfl⟩
  have ha := (G.blockOf_eq_pair hm (v := a) (f := f)).mpr (by rw [hab]; simp)
  have hb := (G.blockOf_eq_pair hm (v := b) (f := f)).mpr (by rw [hab]; simp)
  have hne : a ≠ b := by simpa [hab,Sym2.mk_isDiag_iff] using G.free_loopless f
  rw [hab,Sym2.map_mk,Sym2.mk_isDiag_iff]
  constructor
  · intro he
    cases hv : G.merge hm C a with
    | none => exact ha ▸ (G.merge_none hm C).mp hv
    | some u =>
      exact (hne (((G.merge_some hm C).mp hv).trans
        ((G.merge_some hm C).mp (he.symm.trans hv)).symm)).elim
  exact fun hf => ((G.merge_none hm C).mpr (ha.symm ▸ hf)).trans
    ((G.merge_none hm C).mpr (hb.symm ▸ hf)).symm

theorem merge_free_avoids (f : Live G.free (G.merge hm C)) :
    none ∉ (G.contract (G.merge hm C)).free f := by
  intro hn
  obtain ⟨v,hv,he⟩ := Sym2.mem_map.mp hn
  have hc := (G.merge_none hm C).mp he
  rw [(G.blockOf_eq_pair hm).mpr hv] at hc
  exact f.property ((G.merge_free_diag hm C f.val).mpr hc)

theorem merge_free_some (f : Live G.free (G.merge hm C)) (u : {v : V // G.blockOf hm v ∉ C}) :
    some u ∈ (G.contract (G.merge hm C)).free f ↔ u.val ∈ G.free f.val := by
  constructor
  · intro hs
    obtain ⟨v,hv,he⟩ := Sym2.mem_map.mp hs
    exact (G.merge_some hm C).mp he ▸ hv
  exact fun hu => Sym2.mem_map.mpr ⟨u.val,hu,(G.merge_some hm C).mpr rfl⟩

theorem merge_free : (G.contract (G.merge hm C)).FreeMatching := by
  intro v
  refine card_le_one.mpr fun f hf g hg => ?_
  have hf' := (mem_incidence.mp hf).1
  have hg' := (mem_incidence.mp hg).1
  cases v with
  | none => exact (G.merge_free_avoids hm C f hf').elim
  | some u =>
    exact Subtype.ext (G.free_unique hm ((G.merge_free_some hm C f u).mp hf')
      ((G.merge_free_some hm C g u).mp hg'))

/-- The new singleton of the contracted instance. -/
def mergedRoot : (G.contract (G.merge hm C)).Block :=
  .inr ⟨none,G.merge_free_avoids hm C⟩

theorem merge_unmatched (v : {v : V // ∀ f, v ∉ G.free f})
    (f : Live G.free (G.merge hm C)) :
    G.merge hm C v.val ∉ (G.contract (G.merge hm C)).free f := by
  cases h : G.merge hm C v.val with
  | none => exact G.merge_free_avoids hm C f
  | some u =>
    rw [G.merge_free_some hm C]
    rw [← (G.merge_some hm C).mp h]
    exact v.property f.val

/-- Each original block has a canonical image, including a block
that was itself a singleton before the contraction. -/
def mergeBlock : G.Block → (G.contract (G.merge hm C)).Block
  | .inl f =>
    if h : Sum.inl f ∈ C then G.mergedRoot hm C
    else .inl ⟨f,fun hd => h ((G.merge_free_diag hm C f).mp hd)⟩
  | .inr v => .inr ⟨G.merge hm C v.val,G.merge_unmatched hm C v⟩

theorem mergeBlock_singleton (v : {v : V // ∀ f, v ∉ G.free f}) :
    ∃ w, G.mergeBlock hm C (.inr v) = .inr w := ⟨_,rfl⟩

theorem merge_blockOf (v : V) :
    (G.contract (G.merge hm C)).blockOf (G.merge_free hm C) (G.merge hm C v) =
      G.mergeBlock hm C (G.blockOf hm v) := by
  generalize he : G.blockOf hm v = b
  cases b with
  | inl f =>
    rw [mergeBlock]
    split
    next h =>
      rw [(G.merge_none hm C).mpr (he.symm ▸ h),mergedRoot]
      exact ((G.contract _).blockOf_eq_singleton (G.merge_free hm C)).mpr rfl
    apply ((G.contract _).blockOf_eq_pair (G.merge_free hm C)).mpr
    exact Sym2.mem_map.mpr ⟨v,(G.blockOf_eq_pair hm).mp he,rfl⟩
  | inr u =>
    rw [mergeBlock]
    apply ((G.contract _).blockOf_eq_singleton (G.merge_free hm C)).mpr
    exact congrArg _ ((G.blockOf_eq_singleton hm).mp he)

@[simp] theorem mergeBlock_root {b : G.Block} :
    G.mergeBlock hm C b = G.mergedRoot hm C ↔ b ∈ C := by
  cases b with
  | inl f =>
    rw [mergeBlock]
    split <;> simp_all [mergedRoot]
  | inr v =>
    simp [mergeBlock,mergedRoot,Subtype.ext_iff,
      (G.blockOf_eq_singleton hm (u := v)).mpr rfl]

theorem mergeBlock_eq_iff {a b : G.Block} :
    G.mergeBlock hm C a = G.mergeBlock hm C b ↔ a = b ∨ (a ∈ C ∧ b ∈ C) := by
  constructor
  · intro he
    by_cases ha : a ∈ C
    · exact .inr ⟨ha,(G.mergeBlock_root hm C).mp
        (he.symm.trans ((G.mergeBlock_root hm C).mpr ha))⟩
    have hb : b ∉ C := fun h => ha ((G.mergeBlock_root hm C).mp
      (he.trans ((G.mergeBlock_root hm C).mpr h)))
    left
    cases a with
    | inl f =>
      rw [mergeBlock,dite_eq_right ha] at he
      cases b with
      | inl g =>
        rw [mergeBlock,dite_eq_right hb] at he
        exact congrArg _ (congrArg Subtype.val (Sum.inl.inj he))
      | inr => contradiction
    | inr u =>
      rw [mergeBlock] at he
      cases b with
      | inl g =>
        rw [mergeBlock,dite_eq_right hb] at he
        contradiction
      | inr v =>
        have huv : G.merge hm C u.val = G.merge hm C v.val :=
          congrArg Subtype.val (Sum.inr.inj he)
        have hv : G.blockOf hm v.val ∉ C := by rwa [(G.blockOf_eq_singleton hm (u := v)).mpr rfl]
        have h := (G.merge_some hm C).mp
          (huv.trans ((G.merge_some hm C (u := ⟨_,hv⟩)).mpr rfl))
        exact congrArg Sum.inr (Subtype.ext h)
  rintro (rfl | ⟨ha,hb⟩)
  · rfl
  exact ((G.mergeBlock_root hm C).mpr ha).trans ((G.mergeBlock_root hm C).mpr hb).symm


theorem mergeBlock_surjective (hne : C.Nonempty) : Function.Surjective (G.mergeBlock hm C) := by
  intro b
  obtain ⟨u,rfl⟩ := (G.contract _).blockOf_surjective (G.merge_free hm C) b
  obtain ⟨v,rfl⟩ := G.merge_surjective hm C hne u
  exact ⟨_,(G.merge_blockOf hm C v).symm⟩

variable [Fintype V]

/-- At least two original vertices coincide after merging a genuine free pair. -/
theorem merge_card_lt {f : F} (hf : Sum.inl f ∈ C) :
    Fintype.card (Option {v : V // G.blockOf hm v ∉ C}) < Fintype.card V := by
  apply Fintype.card_lt_of_surjective_not_injective (G.merge hm C)
    (G.merge_surjective hm C ⟨_,hf⟩)
  intro hinj
  have he := (G.merge_free_diag hm C f).mpr hf
  obtain ⟨a,b,hab⟩ : ∃ a b, G.free f = s(a,b) := by
    obtain ⟨a,b⟩ := G.free f
    exact ⟨a,b,rfl⟩
  rw [hab,Sym2.map_mk,Sym2.mk_isDiag_iff] at he
  apply G.free_loopless f
  rw [hab,Sym2.mk_isDiag_iff,hinj he]

/-- Exactly the contracted blocks are replaced by the new singleton. -/
theorem merge_block_card :
    Fintype.card (G.contract (G.merge hm C)).Block + C.card = Fintype.card G.Block + 1 := by
  let L := (univ \ C).image (G.mergeBlock hm C)
  have he : insert (G.mergedRoot hm C) L = univ := by
    apply eq_univ_of_forall
    intro b
    obtain ⟨u,rfl⟩ := (G.contract _).blockOf_surjective (G.merge_free hm C) b
    cases u with
    | none =>
      apply mem_insert.mpr
      exact .inl (((G.contract _).blockOf_eq_singleton (G.merge_free hm C)).mpr rfl)
    | some v =>
      apply mem_insert.mpr
      right
      exact mem_image.mpr ⟨G.blockOf hm v.val,mem_sdiff.mpr ⟨mem_univ _,v.property⟩,
        (G.merge_blockOf hm C v.val).symm.trans
          (congrArg _ ((G.merge_some hm C (u := v)).mpr rfl))⟩
  have hout : G.mergedRoot hm C ∉ L := by
    intro h
    obtain ⟨a,ha,har⟩ := mem_image.mp h
    exact (mem_sdiff.mp ha).2 ((G.mergeBlock_root hm C).mp har)
  have hl : L.card = (univ \ C).card := card_image_of_injOn fun a ha _ _ hab =>
    ((G.mergeBlock_eq_iff hm C).mp hab).resolve_right (fun h => (mem_sdiff.mp ha).2 h.1)
  have hc := congrArg Finset.card he
  rw [card_insert_of_notMem hout,hl,card_univ] at hc
  have h := card_sdiff_add_card_eq_card (subset_univ C)
  rw [card_univ] at h
  omega

variable [Fintype E] [DecidableEq E]

theorem merge_instance (hi : G.IsInstance) (hne : C.Nonempty) {r : G.Block} (hr : r ∉ C) :
    (G.contract (G.merge hm C)).IsInstance := by
  refine ⟨?_,G.merge_free hm C,?_⟩
  · obtain ⟨v,hv⟩ := G.blockOf_surjective hm r
    have hv' : G.blockOf hm v ∉ C := by rwa [hv]
    exact Fintype.one_lt_card_iff_nontrivial.mpr ⟨none,some ⟨v,hv'⟩,by simp⟩
  simpa [retain] using G.feasible_contract _ (G.merge_surjective hm C hne) hi.2.2

end MAP.Network
