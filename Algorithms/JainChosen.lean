/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JainLoop
public import FaceDecode
public import MAP.JainProgress
import Mathlib.Tactic.Linarith

/-!
# Decoding the rounding step and the final purchases

The rounding threshold is tested by integer multiplication. A final
scan returns exactly the keys whose numerator is the denominator,
with no repetitions and in paid-table order.
-/

@[expose] public section
namespace MAP.Backend.Face

private theorem chosen_sublist (t : Table) (p : Point) (hp : p.1.length = t.length) :
    (chosen t p).Sublist (t.map Prod.fst) := by
  have he : (t.zip p.1).map (fun a => a.1.1) = t.map Prod.fst := by
    conv_rhs => rw [← List.map_fst_zip hp.ge,List.map_map]
    rfl
  rw [← he]
  exact List.filter_sublist.map _

private theorem mem_chosen (t : Table) {vs : List ℕ} (h : ValidTable vs t)
    (p : Point) (hp : p.1.length = t.length) (i : Fin t.length) :
    (indexEquiv t h i).val.1 ∈ chosen t p ↔ p.1.getD i.val 0 = p.2 := by
  have hi : i.val < p.1.length := hp.symm ▸ i.isLt
  simp only [chosen,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨a,⟨ha,hz⟩,he⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp ha
    have hj' : j < t.length := by simpa [hp] using hj
    rw [List.getElem_zip] at he hz
    have hji : (⟨j,hj'⟩ : Fin t.length) = i := by
      apply (indexEquiv t h).injective
      apply key_injective h
      exact he
    have hval : j = i.val := congrArg Fin.val hji
    subst j
    simpa [List.getD,hi] using hz
  · intro hz
    have hj : i.val < (t.zip p.1).length := by simp [hp]
    refine ⟨_,⟨List.getElem_mem hj,?_⟩,?_⟩ <;> rw [List.getElem_zip]
    · simpa [List.getD,hi] using hz
    · rfl

theorem chosen_spec (I : Input) (h : Backend.Valid I) (p : Point)
    (hp : p.1.length = I.2.2.length) (hd : 0 < p.2) :
    (chosen I.2.2 p).Nodup ∧ (∀ k ∈ chosen I.2.2 p, k ∈ I.2.2.map Prod.fst) ∧
      Backend.selection I.2.2 (chosen I.2.2 p) = MAP.JainProgress.selection (decode I h p) := by
  have hs := chosen_sublist I.2.2 p hp
  refine ⟨h.2.1.sublist hs,fun _ hk => hs.subset hk,?_⟩
  ext e
  obtain ⟨i,rfl⟩ := (indexEquiv I.2.2 h.2).surjective e
  have hd' : (p.2 : ℝ) ≠ 0 := by positivity
  rw [Backend.mem_selection,mem_chosen _ h.2 p hp,JainProgress.mem_selection,
    decode_get,div_eq_iff hd',one_mul]
  exact_mod_cast Iff.rfl

private theorem up_ratio (b : ℕ) (z : ℤ) (hd : 0 < b) (hz : 0 ≤ (z : ℝ) / b) :
    (up b z : ℝ) / b = if (1 / 2 : ℝ) ≤ z / b then 1 else (z : ℝ) / b := by
  have hd' : (0 : ℝ) < b := by positivity
  have hn : 0 ≤ z := by
    rw [le_div_iff₀ hd',zero_mul] at hz
    exact_mod_cast hz
  have hh : (1 / 2 : ℝ) ≤ z / b ↔ (b : ℤ) ≤ 2 * z := by
    rw [div_le_div_iff₀ (by norm_num) hd',one_mul,mul_comm (z : ℝ)]
    exact_mod_cast Iff.rfl
  by_cases h : (b : ℤ) ≤ 2 * z
  · rw [up,ite_eq_left h,ite_eq_left (hh.mpr h),Int.cast_natCast,div_self hd'.ne']
  · rw [up,ite_eq_right h,ite_eq_left hn,ite_eq_right (mt hh.mp h)]

theorem decode_roundUp (I : Input) (h : Backend.Valid I) (p : Point)
    (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (hb : ∀ e, 0 ≤ decode I h p e ∧ decode I h p e ≤ 1) :
    decode I h (roundUp p) = MAP.JainProgress.bumped (decode I h p) := by
  funext e
  obtain ⟨i,rfl⟩ := (indexEquiv I.2.2 h.2).surjective e
  have hi : i.val < p.1.length := hp.symm ▸ i.isLt
  have hz := (hb (indexEquiv I.2.2 h.2 i)).1
  rw [decode_get] at hz
  rw [decode_get,JainProgress.bumped,decode_get]
  simpa [roundUp,List.getD,hi] using up_ratio p.2 _ hd hz

end MAP.Backend.Face
