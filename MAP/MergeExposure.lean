/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.MergePath
public import MAP.Merge
public import MAP.ContractEndpoint

/-!
# Exposure after merging inactive blocks

The merged block is a singleton with two interchangeable endpoints.
Map the whole merged set to its first endpoint. Its second endpoint
can realize every exit needed when shortening an alternating path.
-/

@[expose] public section
namespace MAP.Endpoint

open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} [Fintype F] [DecidableEq V] [DecidableEq F]
    (G : Network V F E) (hm : G.FreeMatching) (C : Finset G.Block) (o : Orientation G)

local notation "H" => (G.contract (G.merge hm C))

/-- Keep each surviving orientation and use the first side for the merged vertex. -/
def mergeOrientation : Orientation H where
  side
    | none => false
    | some u => o.side u.val
  separates := by
    intro f u v hf
    obtain ⟨x,y,he⟩ : ∃ x y, G.free f.val = s(x,y) := by
      obtain ⟨x,y⟩ := G.free f.val
      exact ⟨x,y,rfl⟩
    have h : Sum.inl f.val ∉ C := fun h => f.property ((G.merge_free_diag hm C _).mpr h)
    have hx : G.blockOf hm x ∉ C := by
      rwa [(G.blockOf_eq_pair hm (f := f.val)).mpr (by rw [he]; simp)]
    have hy : G.blockOf hm y ∉ C := by
      rwa [(G.blockOf_eq_pair hm (f := f.val)).mpr (by rw [he]; simp)]
    change (G.free f.val).map (G.merge hm C) = s(u,v) at hf
    rw [he,Sym2.map_mk,(G.merge_some hm C (u := ⟨_,hx⟩)).mpr rfl,
      (G.merge_some hm C (u := ⟨_,hy⟩)).mpr rfl] at hf
    rcases Sym2.eq_iff.mp hf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact o.separates _ _ _ he
    · exact (o.separates _ _ _ he).symm

variable (r : G.Block) (hr : r ∉ C)
local notation "B" => ({G.mergeBlock hm C r} : Finset (Network.Block H))

include hr in
private def mergeInactive (d : Inactive G {r}) : Inactive H B :=
  ⟨G.mergeBlock hm C d.val, fun hd =>
    ((G.mergeBlock_eq_iff hm C).mp (mem_singleton.mp hd)).elim
      (fun he => d.property (mem_singleton.mpr he)) (fun he => hr he.2)⟩

include hr in
private def center : Inactive H B :=
  ⟨G.mergedRoot hm C, fun he => hr ((G.mergeBlock_root hm C).mp (mem_singleton.mp he).symm)⟩

include hr in
private def mergePoint : Point G {r} → Point H B
  | none => none
  | some (d,t) => some (mergeInactive G hm C r hr d,if d.val ∈ C then false else t)

local notation "πₘ" => (mergePoint G hm C r hr)
local notation "aₘ" => (some (center G hm C r hr,false))
local notation "bₘ" => (some (center G hm C r hr,true))

private theorem mergePoint_center (d : Inactive G {r}) (t : Bool) :
    πₘ (some (d,t)) = aₘ ↔ d.val ∈ C := by
  by_cases hd : d.val ∈ C <;>
    simp [mergePoint,center,mergeInactive,Subtype.ext_iff,hd]

private theorem mergePoint_ne (x : Point G {r}) : πₘ x ≠ bₘ := by
  rcases x with _ | ⟨d,t⟩
  · simp [mergePoint]
  by_cases hd : d.val ∈ C <;>
    simp [mergePoint,center,mergeInactive,Subtype.ext_iff,hd]

private theorem mergePoint_inj (x y : Point G {r}) (hx : πₘ x ≠ aₘ)
    (he : πₘ x = πₘ y) : x = y := by
  rcases x with _ | ⟨d,t⟩ <;> rcases y with _ | ⟨e,u⟩
  · rfl
  · contradiction
  · contradiction
  have hd := mt (mergePoint_center G hm C r hr d t).mpr hx
  have he' := mt (mergePoint_center G hm C r hr e u).mpr (fun h => hx (he.trans h))
  simpa [mergePoint,mergeInactive,Subtype.ext_iff,G.mergeBlock_eq_iff,hd,he'] using he

private theorem tag_mergePoint (x : Point G {r}) :
    tag H B (πₘ x) = (tag G {r} x).map (G.mergeBlock hm C) := by
  rcases x with _ | ⟨d,t⟩ <;> rfl

local notation "oₘ" => (mergeOrientation G hm C o)
local notation "hₘ" => (G.merge_free hm C)

private theorem mergePoint_project (v : V) :
    πₘ (project G {r} hm o v) = project H B hₘ oₘ (G.merge hm C v) := by
  by_cases hv : G.blockOf hm v ∈ ({r} : Finset G.Block)
  · rw [(project_none G {r} hm o).mpr hv,mergePoint]
    exact ((project_none H B hₘ oₘ).mpr
      (by rw [G.merge_blockOf,mem_singleton.mp hv]; exact mem_singleton_self _)).symm
  rw [project,dite_eq_right hv,mergePoint]
  symm
  apply (project_some H B hₘ oₘ).mpr
  refine ⟨G.merge_blockOf hm C v,?_⟩
  by_cases h : G.blockOf hm v ∈ C
  · rw [(G.merge_none hm C).mpr h,ite_eq_left h]; rfl
  · rw [(G.merge_some hm C (u := ⟨_,h⟩)).mpr rfl,ite_eq_right h]; rfl

variable {j : F} (hj : Sum.inl j ∈ C)

include hj in
private theorem merge_flexible {d : Option G.Block} (h : flexible G {j} d) :
    flexible H ∅ (d.map (G.mergeBlock hm C)) := by
  rcases d with _ | (f|v)
  · trivial
  · obtain rfl : f = j := mem_singleton.mp h
    rw [Option.map_some,(G.mergeBlock_root hm C).mpr hj]
    trivial
  · trivial

include hj in
private theorem merge_admits {v : V} {x : Point G {r}} (h : Admits G {r} hm o {j} v x) :
    Admits H B hₘ oₘ ∅ (G.merge hm C v) (πₘ x) := by
  rw [Admits,← mergePoint_project G hm C o r hr,tag_mergePoint,tag_mergePoint]
  exact ⟨congrArg (Option.map (G.mergeBlock hm C)) h.1,
    h.2.imp (congrArg πₘ) (merge_flexible G hm C hj)⟩

include hj in
private theorem merge_adj (x y : Point G {r}) (h : (graph G {r} hm o {j}).Adj x y)
    (hx : πₘ x ≠ aₘ) : (graph H B hₘ oₘ ∅).Adj (πₘ x) (πₘ y) := by
  refine ⟨fun he => h.1 (mergePoint_inj G hm C r hr x y hx he),?_⟩
  by_cases ht : tag H B (πₘ x) = tag H B (πₘ y)
  · exact .inl ht
  have ht' : tag G {r} x ≠ tag G {r} y := fun he => ht (by
    rw [tag_mergePoint,tag_mergePoint,he])
  obtain ⟨e,_,u,v,he,hu,hv⟩ := h.2.resolve_left ht'
  have hu' := merge_admits G hm C o r hr hj hu
  have hv' := merge_admits G hm C o r hr hj hv
  have hl : ¬ ((G.paid e).map (G.merge hm C)).IsDiag := by
    rw [he,Sym2.map_mk,Sym2.mk_isDiag_iff]
    exact fun he' => ht (by rw [hu'.1,hv'.1,he'])
  exact .inr ⟨⟨e,hl⟩,ht,_,_,(congrArg (Sym2.map (G.merge hm C)) he).trans
    (Sym2.map_mk ..),hu',hv'⟩

include hj in
private theorem merge_exit (x y : Point G {r}) (h : (graph G {r} hm o {j}).Adj x y)
    (hx : πₘ x = aₘ) (hy : πₘ y ≠ aₘ) : (graph H B hₘ oₘ ∅).Adj bₘ (πₘ y) := by
  have ha := (merge_adj G hm C o r hr hj y x h.symm hy).symm
  rw [hx] at ha
  exact shift H B hₘ oₘ ∅ (p := aₘ) rfl trivial ha (mergePoint_ne G hm C r hr y).symm

variable [Fintype V]

private theorem merge_matching (x y : Point G {r}) (h : s(x,y) ∈ matching G {r}) :
    (πₘ x = aₘ ∧ πₘ y = aₘ) ∨ (πₘ x ≠ aₘ ∧ πₘ y ≠ aₘ ∧ s(πₘ x,πₘ y) ∈ matching H B) := by
  obtain ⟨d,_,he⟩ := mem_image.mp h
  by_cases hd : d.val ∈ C
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      exact .inl ⟨(mergePoint_center G hm C r hr _ _).mpr hd,
        (mergePoint_center G hm C r hr _ _).mpr hd⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    refine .inr ⟨mt (mergePoint_center G hm C r hr _ _).mp hd,
      mt (mergePoint_center G hm C r hr _ _).mp hd,?_⟩ <;>
    simp only [mergePoint,ite_eq_right hd]
  · exact pair_mem H B _
  · rw [Sym2.eq_swap]
    exact pair_mem H B _

variable [Fintype E]

set_option synthInstance.maxSize 1024

include hr hj in
/-- Each exposable point maps to an exposable point of the merged graph. -/
theorem merge_project_exposed (v : V)
    (hv : project G {r} hm o v ∈ gallaiD (graph G {r} hm o {j})) :
    project H B hₘ oₘ (G.merge hm C v) ∈ gallaiD (graph H B hₘ oₘ ∅) := by
  rw [← mergePoint_project G hm C o r hr]
  exact merge_exposed (p := πₘ) (r := none)
    (matching_ok H B hₘ oₘ ∅) (matching_coverage H B)
    (pair_mem H B (center G hm C r hr)) (by simp [mergePoint])
    (mergePoint_ne G hm C r hr) (mergePoint_inj G hm C r hr) (merge_matching G hm C r hr)
    (merge_adj G hm C o r hr hj) (merge_exit G hm C o r hr hj)
    (matching_ok G {r} hm o {j}) (matching_coverage G {r}) hv

/-- After merging blocks that contain the designated flexible pair but
exclude the root block, the surviving vertices retain exposability. -/
theorem merge_exposure (v₀ : V) {j : F} (hj : Sum.inl j ∈ C) (h₀ : G.blockOf hm v₀ ∉ C) :
    ∃ o' : Orientation H, ∀ v, G.blockOf hm v ∉ C →
      project G {G.blockOf hm v₀} hm o v ∈ gallaiD (graph G {G.blockOf hm v₀} hm o {j}) →
      project H {(H).blockOf hₘ (G.merge hm C v₀)} hₘ o' (G.merge hm C v) ∈
        gallaiD (graph H {(H).blockOf hₘ (G.merge hm C v₀)} hₘ o' ∅) := by
  refine ⟨oₘ,fun v _ hv => ?_⟩
  rw [G.merge_blockOf]
  exact merge_project_exposed G hm C o _ h₀ hj v hv

end MAP.Endpoint
