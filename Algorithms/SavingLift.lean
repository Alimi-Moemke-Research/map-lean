/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MergeInputIso
public import MAP.MergeLift

/-!
# Lifting a purchase through a labelled contraction

An unmerged root keeps its name, including the first endpoint used
to name a genuine free pair. The two purchases can be concatenated
because every surviving paid key refers to its original label.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Contraction

set_option synthInstance.maxSize 1024

variable (I : Input) (h : Valid I) (hm : (network I h).FreeMatching)
    (C : List ℕ) (hne : (decodeBlocks I C h).Nonempty)

local notation "G" => (network I h)
local notation "D" => (decodeBlocks I C h)
local notation "πₘ" => (Network.merge G hm D)
local notation "H" => (Network.contract G πₘ)
local notation "J" => (collapse I C)
local notation "hⱼ" => (collapse_valid I h C)
local notation "φ" => (collapseIso I h hm C hne)

theorem collapse_root (r : (network I h).Block) (hr : r ∉ D) :
    ∃ r' : (network J hⱼ).Block,
      (representative J hⱼ r').val = (representative I h r).val ∧
        r' = (φ).blockEquiv ((H).blockOf ((G).merge_free hm D)
          (πₘ (representative I h r))) := by
  have hn : (representative I h r).val ∉ mergedNames I C := by
    rwa [mem_mergedNames I h hm,blockOf_representative]
  refine ⟨_,?_,rfl⟩
  rw [(G).merge_blockOf,blockOf_representative]
  cases r with
  | inl f =>
    rw [Network.mergeBlock,dite_eq_right hr,Network.Iso.blockEquiv_inl]
    change projectName (mergedNames I C) (representative I h (.inl f)).val = _
    exact ite_eq_right hn
  | inr v =>
    rw [Network.mergeBlock,Network.Iso.blockEquiv_inr]
    change ((φ).v (πₘ v.val)).val = v.val.val
    rw [collapseIso_v_merge]
    exact ite_eq_right hn

include hm in
theorem collapse_card_lt {f : Entry I.2.1} (hf : Sum.inl f ∈ D) :
    Fintype.card (Vtx J) < Fintype.card (Vtx I) := by
  rw [← Fintype.card_congr (collapseIso I h hm C ⟨_,hf⟩).v]
  exact (G).merge_card_lt hm D hf

include hm hne in
theorem collapse_block_card :
    Fintype.card (network J hⱼ).Block + (decodeBlocks I C h).card =
      Fintype.card (network I h).Block + 1 := by
  rw [← Fintype.card_congr (φ).blockEquiv]
  exact (G).merge_block_card hm D

theorem collapse_selection (ys : List ℕ) (hsub : ys ⊆ (collapse I C).2.2.map Prod.fst) :
    selection I.2.2 ys =
      ((selection (collapse I C).2.2 ys).map (φ).symm.e.toEmbedding).map
        (original (network I h).paid πₘ) := by
  ext e
  rw [mem_selection]
  constructor
  · intro he
    obtain ⟨a,ha⟩ := mem_keys_iff.mp (hsub he)
    have hmem : a ∈ selection (collapse I C).2.2 ys := (mem_selection _ _).mpr (ha.symm ▸ he)
    refine mem_map.mpr ⟨_,mem_map.mpr ⟨a,hmem,rfl⟩,?_⟩
    apply key_injective h.2
    exact (collapseIso_e_symm_key I h hm C hne a).trans ha
  · intro he
    obtain ⟨b,hb,rfl⟩ := mem_map.mp he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hb
    change ((φ).e.symm a).val.val.1 ∈ ys
    rw [collapseIso_e_symm_key]
    exact (mem_selection _ _).mp ha

include hne in
theorem collapse_lift (P ys : List ℕ)
    (hp : (network I h).GoodOn hm D (selection I.2.2 P) ∅)
    (hsub : ys ⊆ (collapse I C).2.2.map Prod.fst)
    (hf : (network J hⱼ).Feasible (selection (collapse I C).2.2 ys)) :
    (network I h).Feasible (selection I.2.2 (P ++ ys)) ∧
      (selection I.2.2 (P ++ ys)).card ≤
        (selection I.2.2 P).card + (selection (collapse I C).2.2 ys).card := by
  rw [selection_append,collapse_selection I h hm C hne ys hsub]
  exact ⟨(G).merge_lift_feasible hm D hp ((φ).symm.feasible hf),
    (card_union_le _ _).trans (by rw [card_map,card_map])⟩

end MAP.Backend.Saving
