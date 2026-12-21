/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GridCore
public import FaceDecode
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Decoding the grid updates

The raw coordinates count units of size one over the grid denominator.
A separating cut adds one unit to each crossing paid label, including
every parallel copy. A downward step truncates the result at zero.
-/

@[expose] public section
namespace MAP.Backend.Grid

open Finset Cslib.Multigraph Cslib.WeightedCut

variable (I : Input) (h : Valid I) (v : Face.Vec)

noncomputable def raw := Face.decode I h (v,1)

@[simp] theorem raw_get (i : Fin I.2.2.length) :
    raw I h v (Face.indexEquiv I.2.2 h.2 i) = (v.getD i.val 0 : ℝ) := by
  simp [raw]

theorem raw_sum (hlen : v.length = I.2.2.length) :
    (v.sum : ℝ) = ∑ e, raw I h v e := by
  have he : v = List.ofFn (fun i : Fin I.2.2.length => v.getD i.val 0) := by
    apply List.ext_getElem
    · simp [hlen]
    intro i hi _
    simp [List.getD,hi]
  conv_lhs => rw [he,List.sum_ofFn,Int.cast_sum]
  exact sum_equiv (Face.indexEquiv I.2.2 h.2) (fun _ => by simp)
    (fun i _ => (raw_get I h v i).symm)

theorem decode_eq :
    Face.decode I h (v,D I) = fun e => raw I h v e / D I := by
  funext e
  obtain ⟨i,rfl⟩ := (Face.indexEquiv I.2.2 h.2).surjective e
  rw [Face.decode_get,raw_get]

theorem raw_lower (hlen : v.length = I.2.2.length) :
    raw I h (lower v) = fun e => max (raw I h v e - 1) 0 := by
  funext e
  obtain ⟨i,rfl⟩ := (Face.indexEquiv I.2.2 h.2).surjective e
  have hi : i.val < v.length := hlen.symm ▸ i.isLt
  simp [lower,List.getD,hi]

variable (hlen : v.length = I.2.2.length) (hv : ∀ i : Fin I.2.2.length, 0 ≤ v.getD i.val 0)

include hlen hv in
theorem cut_ok (hslack : 0 ≤ Face.slack (Face.cutSep I 2 (v,D I)) (v,D I)) :
    (network I h).CutBounds (Face.decode I h (v,D I)) := by
  have hall := (Face.cutSep_spec I 2 h (v,D I) hlen (D_pos I) hv).1.mp hslack
  have hs := (Face.decode_cut_iff I h 2 (v,D I) (D_pos I)).mp hall
  intro S hS
  simpa only [Nat.cast_ofNat,TightRows.capacity] using hs S hS

private theorem raw_raise (S : List ℕ) {T : Finset (Vtx I)}
    (hm : ∀ u : Vtx I, u.val ∈ S ↔ u ∈ T) (hl : v.length = I.2.2.length) :
    raw I h (Face.combine v (Face.cutRow I 2 S).1 1 1) =
      fun e => raw I h v e + if e ∈ edgeCut (network I h).paid T then 1 else 0 := by
  funext e
  obtain ⟨i,rfl⟩ := (Face.indexEquiv I.2.2 h.2).surjective e
  have hi : i.val < v.length := hl.symm ▸ i.isLt
  have he : (Face.cutRow I 2 S).1.getD i.val 0 =
      Face.cutFlag S (Face.indexEquiv I.2.2 h.2 i).val := by
    simp [Face.cutRow,List.getD,i.isLt,Face.indexEquiv_get]
  rw [raw_get,raw_get,Face.combine_get hi,he,Face.flag_eq h.2 hm]
  simp [network]
  rfl

include hlen hv in
theorem cut_bad (hslack : Face.slack (Face.cutSep I 2 (v,D I)) (v,D I) < 0) :
    ∃ S, IsNonTrivialCut S ∧
      ((edgeCut (network I h).free S).card : ℝ) +
        (∑ e ∈ edgeCut (network I h).paid S, raw I h v e) / D I < 2 ∧
      raw I h (Face.combine v (Face.cutSep I 2 (v,D I)).1 1 1) =
        fun e => raw I h v e + if e ∈ edgeCut (network I h).paid S then 1 else 0 := by
  obtain ⟨S,hn,hs,hr⟩ := (Face.cutSep_spec I 2 h (v,D I) hlen (D_pos I) hv).2 hslack
  obtain ⟨T,ht,hm⟩ := Face.decode_shore I S hn hs
  rw [hr] at hslack ⊢
  refine ⟨T,ht,?_,raw_raise I h v S hm hlen⟩
  have hd : (0 : ℝ) < D I := by exact_mod_cast D_pos I
  have hn' : (Face.slack (Face.cutRow I 2 S) (v,D I) : ℝ) / (D I : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast hslack) hd
  have he := Face.cut_slack I h 2 (v,D I) (D_pos I) hm
  simp only [TightRows.capacity,Nat.cast_ofNat,decode_eq,div_eq_mul_inv,← sum_mul] at he
  rw [div_eq_mul_inv,he] at hn'
  rw [div_eq_mul_inv]
  exact sub_neg.mp hn'

end MAP.Backend.Grid
