/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Contraction
public import Mathlib.Data.Fintype.Sum

/-!
# Simultaneous contraction of disjoint vertex sets

Each selected index names one new vertex. Every vertex outside the
selected sets keeps its original identity.
-/

@[expose] public section
namespace MAP.CycleJoin

open Finset MAP.Contraction

variable {C V : Type} [DecidableEq V]

abbrev Collapsed (S : Finset C) (D : C → Finset V) :=
  ↥S ⊕ {v : V // v ∉ S.biUnion D}

variable (S : Finset C) (D : C → Finset V)

noncomputable def collapse (v : V) : Collapsed S D :=
  if h : v ∈ S.biUnion D then
    .inl ⟨(mem_biUnion.mp h).choose,(mem_biUnion.mp h).choose_spec.1⟩
  else .inr ⟨v,h⟩

theorem collapse_inl {v : V} {i : ↥S}
    (h : collapse S D v = .inl i) : v ∈ D i.val := by
  unfold collapse at h
  split at h
  next hv =>
    have he := Sum.inl.inj h
    subst i
    exact (mem_biUnion.mp hv).choose_spec.2
  next => contradiction

theorem collapse_inr {v : V} {w : {v : V // v ∉ S.biUnion D}}
    (h : collapse S D v = .inr w) : v = w.val := by
  unfold collapse at h
  split at h
  · contradiction
  · exact congrArg Subtype.val (Sum.inr.inj h)

theorem collapse_out {v : V} (hv : v ∉ S.biUnion D) :
    collapse S D v = .inr ⟨v,hv⟩ := by
  simp [collapse,hv]

theorem collapse_mem (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    {i : C} (hi : i ∈ S) {v : V} (hv : v ∈ D i) :
    collapse S D v = .inl ⟨i,hi⟩ := by
  cases h : collapse S D v with
  | inl j =>
    have hh := collapse_inl S D h
    have he : j.val = i := by
      by_contra hn
      exact disjoint_left.mp (hd j.val j.property i hi hn) hh hv
    exact congrArg Sum.inl (Subtype.ext he)
  | inr w =>
    have h' := collapse_inr S D h
    exact False.elim (w.property (h' ▸ mem_biUnion.mpr ⟨i,hi,hv⟩))

theorem collapse_surjective (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (hn : ∀ i ∈ S, (D i).Nonempty) : Function.Surjective (collapse S D) := by
  rintro (i | v)
  · obtain ⟨x,hx⟩ := hn i.val i.property
    exact ⟨x,collapse_mem S D hd i.property hx⟩
  · exact ⟨v.val,collapse_out S D v.property⟩

variable [DecidableEq C] [Fintype V]

/-- Every shore constant on the selected sets is the pullback of its image. -/
theorem lift_collapse_image {T : Finset V}
    (h : ∀ i ∈ S, ∀ u ∈ D i, ∀ v ∈ D i, u ∈ T ↔ v ∈ T) :
    lift (collapse S D) (T.image (collapse S D)) = T := by
  ext v
  rw [mem_lift]
  refine ⟨?_,fun hv => mem_image_of_mem _ hv⟩
  intro hv
  obtain ⟨u,hu,he⟩ := mem_image.mp hv
  cases hq : collapse S D v with
  | inl i =>
    exact (h i.val i.property u (collapse_inl S D (he.trans hq))
      v (collapse_inl S D hq)).mp hu
  | inr w =>
    have huv := (collapse_inr S D (he.trans hq)).trans (collapse_inr S D hq).symm
    exact huv ▸ hu

end MAP.CycleJoin
