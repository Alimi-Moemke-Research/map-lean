/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MergeInput
public import MAP.Merge
public import MAP.NetworkIso

/-!
# Decoding a contraction of whole blocks

Each surviving edge keeps its original key. We identify the new
singleton with the least name in the merged set and each other vertex
with its original name. This identification takes both endpoint maps
to the corresponding rows of the contracted input.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Contraction

section Rows

variable {vs : List ℕ} (xs : List ℕ) {W : Type}
    (q : {v // v ∈ vs} → W) (φ : W ≃ {v // v ∈ keepNames vs xs})
    (hφ : ∀ v, (φ (q v)).val = projectName xs v.val)
    {t : Table} (ht : ValidTable vs t)

include hφ in
theorem live_iff (e : Entry t) :
    ¬ ((endpoints ht e).map q).IsDiag ↔
      projectName xs e.val.2.1 ≠ projectName xs e.val.2.2 := by
  let a : {v // v ∈ vs} := ⟨e.val.2.1,(ht.2 _ e.property).1⟩
  let b : {v // v ∈ vs} := ⟨e.val.2.2,(ht.2 _ e.property).2.1⟩
  have he : endpoints ht e = s(a,b) := rfl
  rw [he,Sym2.map_mk,Sym2.mk_isDiag_iff]
  change ¬ q a = q b ↔ projectName xs a.val ≠ projectName xs b.val
  rw [← hφ a,← hφ b,Ne,Subtype.val_inj,φ.injective.eq_iff]

include hφ in
def label (e : Live (endpoints ht) q) : Entry (projectTable xs t) :=
  ⟨projectRow xs e.val.val,List.mem_map.mpr ⟨e.val.val,List.mem_filter.mpr
    ⟨e.val.property,decide_eq_true ((live_iff xs q φ hφ ht _).mp e.property)⟩,rfl⟩⟩

include hφ in
noncomputable def labelEquiv :
    Live (endpoints ht) q ≃ Entry (projectTable xs t) :=
  Equiv.ofBijective (label xs q φ hφ ht) (by
    constructor
    · intro e f he
      apply Subtype.ext
      apply key_injective ht
      exact congrArg (fun x : Entry (projectTable xs t) => x.val.1) he
    · rintro ⟨e,he⟩
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
      obtain ⟨hm,hne⟩ := List.mem_filter.mp ha
      exact ⟨⟨⟨a,hm⟩,(live_iff xs q φ hφ ht _).mpr (of_decide_eq_true hne)⟩,rfl⟩)

theorem label_endpoints (ht' : ValidTable (keepNames vs xs) (projectTable xs t))
    (e : Live (endpoints ht) q) :
    (Contraction.project (endpoints ht) q e).map φ =
      endpoints ht' (labelEquiv xs q φ hφ ht e) := by
  apply Sym2.map.injective Subtype.val_injective
  simp only [Contraction.project,endpoints,Sym2.map_mk,hφ]
  rfl

end Rows

variable (I : Input) (h : Valid I) (hm : (network I h).FreeMatching)
    (C : List ℕ) (hne : (decodeBlocks I C h).Nonempty)

local notation "G" => (network I h)
local notation "D" => (decodeBlocks I C h)
local notation "X" => (mergedNames I C)
local notation "πₘ" => (Network.merge G hm D)
local notation "Y" => (Option {v : Vtx I // Network.blockOf G hm v ∉ D})

theorem mem_mergedNames (v : Vtx I) :
    v.val ∈ X ↔ (network I h).blockOf hm v ∈ D := by
  simp only [mergedNames,List.mem_filter,decide_eq_true_eq,v.property,true_and,
    blockName_spec I h hm,mem_decodeBlocks]

include hm hne in
theorem pivot_mem : leastName X ∈ X := by
  obtain ⟨b,hb⟩ := hne
  have hr : (representative I h b).val ∈ X := by
    rw [mem_mergedNames I h hm,blockOf_representative]
    exact hb
  exact (leastName_spec hr).1

include hne in
def vertex : Y → Vtx (collapse I C)
  | none => ⟨leastName X,mem_keepNames.mpr
      ⟨(List.mem_filter.mp (pivot_mem I h hm C hne)).1,.inl rfl⟩⟩
  | some v => ⟨v.val.val,mem_keepNames.mpr
      ⟨v.val.property,.inr fun h' => v.property ((mem_mergedNames I h hm C _).mp h')⟩⟩

theorem vertex_merge (u : Vtx I) :
    (vertex I h hm C hne (πₘ u)).val = projectName X u.val := by
  rw [projectName]
  by_cases hu : u.val ∈ X
  · rw [ite_eq_left hu,((network I h).merge_none hm D).mpr ((mem_mergedNames I h hm C _).mp hu)]
    rfl
  · have ho : (network I h).blockOf hm u ∉ D := mt (mem_mergedNames I h hm C _).mpr hu
    rw [ite_eq_right hu,((network I h).merge_some hm D (u := ⟨u,ho⟩)).mpr rfl]
    rfl

include hne in
def vertexEquiv : Y ≃ Vtx (collapse I C) where
  toFun := vertex I h hm C hne
  invFun v := πₘ ⟨v.val,(collapse_vertices I C).subset v.property⟩
  left_inv := by
    rintro (_|u)
    · apply ((network I h).merge_none hm D).mpr
      exact (mem_mergedNames I h hm C _).mp (pivot_mem I h hm C hne)
    · exact ((network I h).merge_some hm D).mpr rfl
  right_inv := by
    intro v
    apply Subtype.ext
    rw [vertex_merge]
    change projectName X v.val = v.val
    rcases (mem_keepNames.mp (show v.val ∈ keepNames I.1 X from v.property)).2 with he | ho
    · simp [projectName,he]
    · simp [projectName,ho]

include hne in
/-- The concrete contraction is the mathematical quotient with new names. -/
noncomputable def collapseIso :
    Network.Iso ((network I h).contract πₘ) (network (collapse I C) (collapse_valid I h C)) where
  v := vertexEquiv I h hm C hne
  f := labelEquiv X πₘ (vertexEquiv I h hm C hne) (vertex_merge I h hm C hne) h.1
  e := labelEquiv X πₘ (vertexEquiv I h hm C hne) (vertex_merge I h hm C hne) h.2
  free := label_endpoints X πₘ (vertexEquiv I h hm C hne) (vertex_merge I h hm C hne)
    h.1 (collapse_valid I h C).1
  paid := label_endpoints X πₘ (vertexEquiv I h hm C hne) (vertex_merge I h hm C hne)
    h.2 (collapse_valid I h C).2

@[simp] theorem collapseIso_v_some (v : {v : Vtx I // (network I h).blockOf hm v ∉ D}) :
    ((collapseIso I h hm C hne).v (some v)).val = v.val.val := rfl

@[simp] theorem collapseIso_v_none :
    ((collapseIso I h hm C hne).v none).val = leastName X := rfl

theorem collapseIso_v_merge (v : Vtx I) :
    ((collapseIso I h hm C hne).v (πₘ v)).val = projectName X v.val :=
  vertex_merge I h hm C hne v

@[simp] theorem collapseIso_f_key (f : Live (network I h).free πₘ) :
    ((collapseIso I h hm C hne).f f).val.1 = f.val.val.1 := rfl

@[simp] theorem collapseIso_e_key (e : Live (network I h).paid πₘ) :
    ((collapseIso I h hm C hne).e e).val.1 = e.val.val.1 := rfl

@[simp] theorem collapseIso_f_symm_key (f : Entry (collapse I C).2.1) :
    ((collapseIso I h hm C hne).f.symm f).val.val.1 = f.val.1 := by
  rw [← collapseIso_f_key I h hm C hne,Equiv.apply_symm_apply]

@[simp] theorem collapseIso_e_symm_key (e : Entry (collapse I C).2.2) :
    ((collapseIso I h hm C hne).e.symm e).val.val.1 = e.val.1 := by
  rw [← collapseIso_e_key I h hm C hne,Equiv.apply_symm_apply]

end MAP.Backend.Saving
