/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceContact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Correctness of one step on the current face

The denominator changes by a factor bounded in terms of the direction
alone. A step of length zero is allowed. In this case the newly discovered
tight row still increases the rank.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset

theorem dot_move (r : Vec) (p : Point) (d : Vec) (b : ℕ) (c : ℤ)
    (h : r.length = p.1.length) :
    dot r (move p d b c).1 = (b : ℤ) * dot r p.1 + c * dot r d := by
  rw [dot_eq h,dot_eq h,dot_eq h,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [move,combine_get i.isLt]
  ring

theorem slack_move (r : Row) (p : Point) (d : Vec) (b : ℕ) (c : ℤ)
    (h : r.1.length = p.1.length) :
    slack r (move p d b c) = (b : ℤ) * slack r p + c * dot r.1 d := by
  unfold slack
  rw [dot_move _ _ _ _ _ h]
  simp only [move,Nat.cast_mul]
  ring

variable {n : ℕ} {rows : Set Row} {p : Point} {d : Vec} {sep : Point → Row}

private theorem scale_pos (d : Vec) : 0 < scale d := Nat.succ_pos _

theorem probe_specs (hp : Valid n rows p) (hsep : Separates n rows sep)
    (hs : ∀ r ∈ rows, Small n r.1) (d : Vec) (l : ℕ) :
    passes sep p d l = true ↔
      ∀ r ∈ rows, 0 ≤ (scale d : ℤ) * slack r p + (l : ℤ) * dot r.1 d := by
  have h := hsep (probe p d l) (by simp [probe,move,hp.1])
    (Nat.mul_pos (scale_pos _) hp.2.1)
  simp only [passes,decide_eq_true_eq,h.1]
  exact forall_congr' fun r => forall_congr' fun hr => by
    rw [probe,slack_move _ _ _ _ _ ((hs r hr).1.trans hp.1.symm)]

/-- Nonnegative variables ensure that the right endpoint fails if the
chosen direction decreases at least one coordinate. -/
theorem upper_fails (hp : Valid n rows p) (hsep : Separates n rows sep)
    (hn : ∀ v : Point, Valid n rows v → ∀ i : Fin n, 0 ≤ v.1.getD i.val 0)
    (hd : ∃ i : Fin n, d.getD i.val 0 < 0) : passes sep p d (upper p d) = false := by
  obtain ⟨i,hi⟩ := hd
  let w := probe p d (upper p d)
  have hw : w.1.length = n := by simp [w,probe,move,hp.1]
  have hw' : 0 < w.2 := Nat.mul_pos (scale_pos _) hp.2.1
  apply Bool.eq_false_iff.mpr
  intro h
  have ha := hn w ⟨hw,hw',((hsep w hw hw').1).mp (of_decide_eq_true h)⟩ i
  have hix : i.val < p.1.length := hp.1.symm ▸ i.isLt
  simp only [w,probe,move,combine_get hix,upper,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at ha
  have hle := (le_abs_self _).trans (abs_get p.1 i.val)
  have hneg : d.getD i.val 0 ≤ -1 := by omega
  have hpos : (0 : ℤ) < scale d := by exact_mod_cast scale_pos d
  have hh := mul_le_mul_of_nonneg_left hneg
    (show (0 : ℤ) ≤ (scale d : ℤ) * ((norm p.1 : ℤ) + 1) by positivity)
  linarith only [hh,ha,mul_le_mul_of_nonneg_left hle hpos.le,hpos]

/-- The selected row is tight at the new feasible point, including
the case that it already constrained the old point. -/
theorem contact_spec (hp : Valid n rows p) (hsep : Separates n rows sep)
    (hs : ∀ r ∈ rows, Small n r.1)
    (hn : ∀ v : Point, Valid n rows v → ∀ i : Fin n, 0 ≤ v.1.getD i.val 0)
    (hw : d.length = n) (hd : ∃ i : Fin n, d.getD i.val 0 < 0) :
    let r := contact sep p d
    r ∈ rows ∧ dot r.1 d < 0 ∧ Valid n rows (advance p d r) ∧ slack r (advance p d r) = 0 := by
  let l := bisect (passes sep p d) (upper p d)
  let r := contact sep p d
  have h0 : passes sep p d 0 = true := by
    refine (probe_specs hp hsep hs d 0).mpr fun t ht => ?_
    simpa only [Nat.cast_zero,zero_mul,add_zero] using
      mul_nonneg (Int.natCast_nonneg (scale d)) (hp.2.2 t ht)
  obtain ⟨_,hok,hbad⟩ := bisect_spec _ _ h0 (upper_fails hp hsep hn hd)
  have hlo := (probe_specs hp hsep hs d l).mp hok
  have hneg : slack r (probe p d (l+1)) < 0 :=
    lt_of_not_ge (fun h => Bool.false_ne_true (hbad.symm.trans (decide_eq_true h)))
  have hr : r ∈ rows := (hsep (probe p d (l+1)) (by simp [probe,move,hp.1])
    (Nat.mul_pos (scale_pos _) hp.2.1)).2 hneg
  have hlen (t : Row) (ht : t ∈ rows) : t.1.length = p.1.length :=
    (hs t ht).1.trans hp.1.symm
  rw [probe,slack_move _ _ _ _ _ (hlen r hr),Nat.cast_add,Nat.cast_one] at hneg
  have hscale : (norm d : ℤ)^2 < scale d := by simp [scale,pow_two]
  obtain ⟨hb,hf,he⟩ := MAP.Face.first_contact
    (a := fun t : ↥rows => slack t.val p) (d := fun t : ↥rows => dot t.val.1 d)
    (fun t => hp.2.2 _ t.property) (fun t => dot_abs (hs _ t.property) hw)
    (Int.natCast_nonneg _) hscale (Int.natCast_nonneg l)
    (fun t => hlo _ t.property) ⟨r,hr⟩ hneg
  change 0 < -dot r.1 d at hb
  have heq : ((dot r.1 d).natAbs : ℤ) = -dot r.1 d := by omega
  refine ⟨hr,neg_pos.mp hb,⟨by simp [advance,move,hp.1],
    Nat.mul_pos (show 0 < (dot r.1 d).natAbs by omega) hp.2.1,?_⟩,?_⟩
  · intro t ht
    change 0 ≤ slack t (advance p d r)
    rw [advance,slack_move _ _ _ _ _ (hlen t ht),heq]
    exact hf ⟨t,ht⟩
  · change slack r (advance p d r) = 0
    rw [advance,slack_move _ _ _ _ _ (hlen r hr),heq]
    exact he

end MAP.Backend.Face
