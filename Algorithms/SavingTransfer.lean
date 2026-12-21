/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SavingLift
public import SavingWeights
public import EndpointTransport
public import MAP.MergeExposure
public import MAP.MergeUnused

/-!
# Unused charges after a labelled contraction

Surviving labels keep their weights and the unmerged root keeps its name.
Transport the exposure bound on the abstract quotient to the contracted
tables, whose row orientations may differ from the quotient orientations.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Endpoint MAP.Contraction

set_option synthInstance.maxSize 1024

variable (I : Input) (h : Valid I) (hi : (network I h).IsInstance)
    (r : (network I h).Block) (C : List ℕ) (w : WCut.Weights) (d : ℕ)

local notation "G" => (network I h)
local notation "D" => (decodeBlocks I C h)
local notation "πₘ" => (Network.merge G (And.left (And.right hi)) D)
local notation "J" => (collapse I C)
local notation "hⱼ" => (collapse_valid I h C)
local notation "H" => (network J hⱼ)
local notation "x₀" => (value (t := Prod.snd (Prod.snd I)) w d)
local notation "x₁" => (value (t := Prod.snd (Prod.snd J)) w d)

/-- Contracting a flagged pair outside the root preserves the cut bounds
and cannot increase either term counting future charges. -/
theorem transfer (hx : (G).CutBounds x₀) {j : Entry I.2.1} (hj : Sum.inl j ∈ D)
    (hr : r ∉ D) :
    ∃ hi' : (H).IsInstance, ∃ r' : (H).Block,
      (representative J hⱼ r').val = (representative I h r).val ∧
      (H).CutBounds x₁ ∧
      (∑ e, x₁ e) = (∑ e : Live (G).paid πₘ, x₀ e.val) ∧
      remaining H {r'} hi'.2.1 (rowOrientation J hⱼ hi'.2.1) x₁ ∅ ≤
        remaining G {r} hi.2.1 (rowOrientation I h hi.2.1) x₀ {j} ∧
      (candidates H {r'} hi'.2.1 (rowOrientation J hⱼ hi'.2.1) x₁ ∅).card ≤
        (candidates G {r} hi.2.1 (rowOrientation I h hi.2.1) x₀ {j}).card := by
  let hm := hi.2.1
  let o := rowOrientation I h hm
  let K := (G).contract πₘ
  let hm' := (G).merge_free hm D
  let u := representative I h r
  let b := K.blockOf hm' (πₘ u)
  have hne : (decodeBlocks I C h).Nonempty := ⟨_,hj⟩
  let φ := collapseIso I h hm C hne
  have hi' := φ.isInstance ((G).merge_instance hm D hi hne hr)
  obtain ⟨r',hname,hr'⟩ := collapse_root I h hm C hne r hr
  refine ⟨hi',r',hname,?_⟩
  let z : Live (G).paid πₘ → ℝ := fun e => x₀ e.val
  have hy : x₁ = z ∘ φ.e.symm := by
    funext e
    unfold z value φ
    rw [Function.comp_apply,collapseIso_e_symm_key]
  rw [hy,hr']
  refine ⟨φ.cutBounds ((G).cutBounds_contract πₘ ((G).merge_surjective hm D hne) hx),
    Equiv.sum_comp φ.e.symm z,?_⟩
  have hroot : (G).blockOf hm u = r := blockOf_representative I h hm r
  obtain ⟨o',hp⟩ := merge_exposure G hm D o u hj (by rwa [hroot])
  rw [hroot] at hp
  obtain ⟨he,hc⟩ := merge_unused G hm D {r} o x₀ hm' {b} o' {j} ∅ hi.1 hx hp
  let o'' := rowOrientation J hⱼ hi'.2.1
  exact ⟨(φ.remaining b hm' hi'.2.1 o' o'' z).trans_le he,
    (φ.candidates_card b hm' hi'.2.1 o' o'' z).trans_le hc⟩

end MAP.Backend.Saving
