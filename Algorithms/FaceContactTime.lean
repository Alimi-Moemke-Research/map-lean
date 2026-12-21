/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceContact
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Ring

/-!
# Running time and growth at first contact

The binary search keeps the current point and direction as parameters
of the separation test. After choosing a tight row, the norm of the
new integer representation grows by a factor bounded in terms of the
direction and the absolute value of the row's right side.
-/

@[expose] public section
namespace MAP.Backend.Face

open Turing.MultiTapeTM

@[fun_prop] theorem scale_polytime : ComputableInPolyTime scale encVec encNat := by
  unfold scale
  fun_prop

@[fun_prop] theorem upper_polytime :
    ComputableInPolyTime (fun x : Point × Vec => upper x.1 x.2)
      (encProd encPoint encVec) encNat := by
  unfold upper
  fun_prop

@[fun_prop] theorem probe_polytime :
    ComputableInPolyTime (fun x : (Point × Vec) × ℕ => probe x.1.1 x.1.2 x.2)
      (encProd (encProd encPoint encVec) encNat) encPoint := by
  have hp := ComputableInPolyTime.fst (encProd encPoint encVec) encNat
  have hl := ComputableInPolyTime.snd (encProd encPoint encVec) encNat
  exact move_polytime.comp
    (hp.prod ((scale_polytime.comp hp.snd').prod (ComputableInPolyTime.intBin_natCast.comp hl)))

@[fun_prop] theorem advance_polytime :
    ComputableInPolyTime (fun x : (Point × Vec) × Row => advance x.1.1 x.1.2 x.2)
      (encProd (encProd encPoint encVec) encRow) encPoint := by
  have hp := ComputableInPolyTime.fst (encProd encPoint encVec) encRow
  have hr := ComputableInPolyTime.snd (encProd encPoint encVec) encRow
  have hb := ComputableInPolyTime.intBin_natAbs.comp (dot_polytime.comp (hr.fst'.prod hp.snd'))
  have hc := slack_polytime.comp (hr.prod hp.fst')
  exact move_polytime.comp (hp.prod (hb.prod hc))

section Search

variable {α : Type} {enc : α ↪ List Bool} (sep : α → Point → Row)
    (hs : ComputableInPolyTime (fun x : α × Point => sep x.1 x.2)
      (encProd enc encPoint) encRow)
include hs

theorem passes_polytime :
    ComputableInPolyTime (fun x : (α × Point × Vec) × ℕ =>
      passes (sep x.1.1) x.1.2.1 x.1.2.2 x.2)
      (encProd (encProd enc (encProd encPoint encVec)) encNat) encBool := by
  have hx := ComputableInPolyTime.fst (encProd enc (encProd encPoint encVec)) encNat
  have hl := ComputableInPolyTime.snd (encProd enc (encProd encPoint encVec)) encNat
  have hv := probe_polytime.comp (hx.snd'.prod hl)
  have hr := hs.comp (hx.fst'.prod hv)
  exact ComputableInPolyTime.intBin_le' (.const 0) (slack_polytime.comp (hr.prod hv))

theorem contact_polytime :
    ComputableInPolyTime (fun x : α × Point × Vec => contact (sep x.1) x.2.1 x.2.2)
      (encProd enc (encProd encPoint encVec)) encRow := by
  have ha := ComputableInPolyTime.fst enc (encProd encPoint encVec)
  have hp := ComputableInPolyTime.snd enc (encProd encPoint encVec)
  have hb := bisect_polytime (fun x : α × Point × Vec => passes (sep x.1) x.2.1 x.2.2)
    (passes_polytime sep hs)
  have hl := hb.comp (ComputableInPolyTime.id'.prod (upper_polytime.comp hp))
  have hv := probe_polytime.comp (hp.prod (ComputableInPolyTime.binary_add' hl (.const 1)))
  exact hs.comp (ha.prod hv)

end Search

variable {n : ℕ} {p : Point} {d : Vec} {r : Row}

theorem dot_natAbs_le {u v : Vec} (hu : Small n u) (hv : v.length = n) :
    (dot u v).natAbs ≤ norm v := by
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  exact dot_abs hu hv

theorem slack_natAbs_le (hp : p.1.length = n) (hr : Small n r.1) :
    (slack r p).natAbs ≤ norm p.1 + r.2.natAbs * p.2 := by
  unfold slack
  refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (dot_natAbs_le hr hp) ?_)
  rw [Int.natAbs_mul,Int.natAbs_natCast]

/-- A single update has controlled growth without any sign requirement
on the slack or slope. -/
theorem advance_norm (hp : p.1.length = n) (hd : d.length = n) (hr : Small n r.1) :
    norm (advance p d r).1 + (advance p d r).2 ≤
      (norm p.1 + p.2) * ((r.2.natAbs + 3) * norm d) := by
  have hb := dot_natAbs_le hr hd
  have hs := slack_natAbs_le hp hr
  have hc := norm_combine p.1 d (dot r.1 d).natAbs (slack r p) (hp.trans hd.symm)
  rw [Int.natAbs_natCast] at hc
  calc
    _ ≤ norm d * norm p.1 + (norm p.1 + r.2.natAbs * p.2) * norm d + norm d * p.2 :=
      Nat.add_le_add (hc.trans (Nat.add_le_add (Nat.mul_le_mul_right _ hb)
        (Nat.mul_le_mul_right _ hs))) (Nat.mul_le_mul_right _ hb)
    _ ≤ _ + (norm p.1 * r.2.natAbs + norm p.1 + 2 * p.2) * norm d :=
      Nat.le_add_right _ _
    _ = _ := by ring

end MAP.Backend.Face
