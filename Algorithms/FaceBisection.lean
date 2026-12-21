/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Function.Iterate

/-!
# Bisection with binary endpoints

Each round retains an interval with a positive test on the left and a
negative test on the right. Once the endpoints are consecutive, testing
the rounded-down midpoint leaves them unchanged. A fixed number of
rounds equal to the bit length of the initial bound therefore suffices,
without any monotonicity assumption on the test.
-/

@[expose] public section
namespace MAP.Backend.Face

open Turing.MultiTapeTM

def bisectMidpoint (p : ℕ × ℕ) : ℕ := (p.1 + p.2) >>> 1

def bisectStep (ok : ℕ → Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  if ok (bisectMidpoint p) then (bisectMidpoint p,p.2) else (p.1,bisectMidpoint p)

def bisect (ok : ℕ → Bool) (bound : ℕ) : ℕ :=
  ((bisectStep ok)^[bound.size] (0,bound)).1

private theorem midpoint_eq (p : ℕ × ℕ) : bisectMidpoint p = (p.1 + p.2) / 2 := by
  rw [bisectMidpoint,Nat.shiftRight_eq_div_pow,pow_one]

private theorem interval_spec (ok : ℕ → Bool) (n : ℕ) (p : ℕ × ℕ)
    (hlt : p.1 < p.2) (hwidth : p.2 - p.1 ≤ 2 ^ n)
    (hl : ok p.1 = true) (hr : ok p.2 = false) :
    let l := ((bisectStep ok)^[n] p).1
    l < p.2 ∧ ok l = true ∧ ok (l + 1) = false := by
  induction n generalizing p with
  | zero =>
    rw [pow_zero] at hwidth
    exact ⟨hlt,hl,show ok (p.1 + 1) = false by rwa [show p.1 + 1 = p.2 by omega]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rw [pow_succ] at hwidth
    have hm := midpoint_eq p
    have hlt' : bisectMidpoint p < p.2 := by omega
    cases h : ok (bisectMidpoint p) with
    | true =>
      rw [bisectStep,ite_eq_left h]
      exact ih (bisectMidpoint p,p.2) hlt' (by dsimp; omega) h hr
    | false =>
      rw [bisectStep,ite_eq_right (by simp [h])]
      have hn : bisectMidpoint p ≠ p.1 := by rintro he; simp [he,hl] at h
      have hh := ih (p.1,bisectMidpoint p) (by dsimp; omega) (by dsimp; omega) hl h
      exact ⟨hh.1.trans hlt',hh.2⟩

theorem bisect_spec (ok : ℕ → Bool) (bound : ℕ)
    (h0 : ok 0 = true) (hb : ok bound = false) :
    bisect ok bound < bound ∧ ok (bisect ok bound) = true ∧ ok (bisect ok bound + 1) = false := by
  have hn : 0 < bound := Nat.pos_of_ne_zero fun h => by simp [h,h0] at hb
  exact interval_spec ok bound.size (0,bound) hn
    (by simpa using (Nat.lt_size_self bound).le) h0 hb

/-- Both endpoints remain bounded on all inputs, including those
that do not satisfy the endpoint tests. -/
private theorem interval_bounds (ok : ℕ → Bool) (bound n : ℕ) :
    let p := (bisectStep ok)^[n] (0,bound)
    p.1 ≤ bound ∧ p.2 ≤ bound := by
  induction n with
  | zero => exact ⟨Nat.zero_le _,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let p := (bisectStep ok)^[n] (0,bound)
    have hh : p.1 ≤ bound ∧ p.2 ≤ bound := ih
    have hm : bisectMidpoint p ≤ bound := by rw [midpoint_eq]; omega
    change (bisectStep ok p).1 ≤ bound ∧ (bisectStep ok p).2 ≤ bound
    unfold bisectStep
    split
    · exact ⟨hm,hh.2⟩
    · exact ⟨hh.1,hm⟩

variable {α : Type} {enc : α ↪ List Bool} (f : α → ℕ → Bool)
    (hf : ComputableInPolyTime (fun x : α × ℕ => f x.1 x.2)
      (encProd enc encNat) encBool)
include hf

private theorem step_polytime :
    ComputableInPolyTime (fun x : α × (ℕ × ℕ) => bisectStep (f x.1) x.2)
      (encProd enc (encProd encNat encNat)) (encProd encNat encNat) := by
  have ha := ComputableInPolyTime.fst enc (encProd encNat encNat)
  have hp := ComputableInPolyTime.snd enc (encProd encNat encNat)
  have hm := ComputableInPolyTime.binary_shiftRight'
    (ComputableInPolyTime.binary_add' hp.fst' hp.snd') (.const 1)
  exact (hf.comp (ha.prod hm)).ite (hm.prod hp.snd') (hp.fst'.prod hm)

theorem bisect_polytime :
    ComputableInPolyTime (fun x : α × ℕ => bisect (f x.1) x.2)
      (encProd enc encNat) encNat := by
  have ha := ComputableInPolyTime.fst enc encNat
  have hb := ComputableInPolyTime.snd enc encNat
  have hn := ComputableInPolyTime.binary_size.comp hb
  have hp := (ComputableInPolyTime.const (encIn := encProd enc encNat)
    (encOut := encNat) 0).prod hb
  have hloop := ComputableInPolyTime.iterateWith (step := fun a => bisectStep (f a))
    ha hn hp (step_polytime f hf) (hb.prod hb).polyBounded_length
    (by
      intro x i _
      obtain ⟨hl,hr⟩ := interval_bounds (f x.1) x.2 i
      simp only [length_encProd]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 (length_encNat_mono hl))
        (Nat.le_refl _)) (length_encNat_mono hr))
  exact hloop.fst'

end MAP.Backend.Face
