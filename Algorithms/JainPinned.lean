/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JainLoop
public import FacePinnedDecode
public import FaceReduce
public import MAP.FractionalHeavy
public import MAP.JainProgress
import Mathlib.Data.List.GetD

/-! # A basic point that fixes all current zeros and ones -/

@[expose] public section
namespace MAP.Backend.Face

open Finset MAP.BasicPoint MAP.TightRows

variable (I : Input) (h : Backend.Valid I) (k : ℕ) (c : Vec) (p : Point)

/-- All inequalities refer to the same labelled network. -/
def Allowed : Prop :=
  p.1.length = I.2.2.length ∧ 0 < p.2 ∧
  (∀ e, 0 ≤ decode I h p e ∧ decode I h p e ≤ 1) ∧ Safe (network I h) (decode I h p) k

theorem allowed_iff :
    Allowed I h k p ↔ Valid I.2.2.length (boxRows I.2.2.length true ∪ cutRows I k) p := by
  rw [valid_iff I h]
  simp [Allowed]

theorem prices_nonneg (hc : c.length = I.2.2.length) (hnc : ∀ z ∈ c, 0 ≤ z)
    (e : Entry I.2.2) : 0 ≤ prices I h c e := by
  let i := (indexEquiv I.2.2 h.2).symm e
  have hi : i.val < c.length := hc.symm ▸ i.isLt
  unfold prices
  rw [List.getD_eq_getElem _ _ hi]
  exact_mod_cast hnc _ (List.getElem_mem _)

theorem pinned_spec (hc : c.length = I.2.2.length) (hnc : ∀ z ∈ c, 0 ≤ z)
    (hp : Allowed I h k p) :
    let q := pinned ((I,k),c) p
    let x := decode I h p
    let y := decode I h q
    Allowed I h k q ∧ (∀ e, x e = 0 ∨ x e = 1 → y e = x e) ∧
    (∑ e, prices I h c e * y e) ≤ (∑ e, prices I h c e * x e) ∧
    ((∀ e, y e = 0 ∨ y e = 1) ∨ ∃ e, 1 / 2 ≤ y e ∧ y e < 1) := by
  let q := pinned ((I,k),c) p
  have hv := (allowed_iff I h k p).mp hp
  have hn : ∀ v, Valid I.2.2.length
      (boxRows I.2.2.length true ∪ cutRows I k ∪ pins I.2.2.length p) v →
      ∀ i : Fin I.2.2.length, 0 ≤ v.1.getD i.val 0 :=
    fun v hv i => ((box_iff _ _ _).mp (fun _ hr => hv.unpin.2.2 _ (.inl hr)) i).1
  obtain ⟨hv',hker,hcost⟩ := run_spec (freeze_spec I k p h)
    (frozen_rows_bound I k p) hn hc hnc hv.pin
  have hq := (allowed_iff I h k q).mpr hv'.unpin
  refine ⟨hq,decode_pinned I h hv hv',?_,?_⟩
  · change value c q ≤ value c p at hcost
    rw [value,value,decode_dot I h q c hc,decode_dot I h p c hc] at hcost
    exact hcost
  · by_cases hr : Nonempty (Vtx I)
    · obtain ⟨r⟩ := hr
      have hb := decode_basis I h k true q hv'.unpin hker.unpin r
      exact Residual.fractional_heavy _ _ hq.2.2.1 hb
    · exact .inl fun e => (hr ⟨⟨e.val.2.1,(h.2.2 _ e.property).1⟩⟩).elim

end MAP.Backend.Face
