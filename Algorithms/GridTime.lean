/- SPDX-License-Identifier: Apache-2.0 -/
module

public import GridCore
import FaceOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.Nat.Size

/-!
# Running time of the grid approximation

Every failed test raises each coordinate by at most one. A successful
test can only decrease the trial coordinates. Consequently, the current
and saved vectors have polynomial encoding length throughout the search,
including on malformed input tables.
-/

@[expose] public section
namespace MAP.Backend.Grid

open Turing.MultiTapeTM

abbrev encState := encProd Face.encVec Face.encVec

@[fun_prop] theorem N_time : ComputableInPolyTime N encInput encUnary := by
  unfold N
  fun_prop

@[fun_prop] theorem D_time : ComputableInPolyTime D encInput encUnary :=
  ComputableInPolyTime.unary_mul' (.const 256) ((ComputableInPolyTime.unary_pow 4).comp N_time)

@[fun_prop] theorem fuel_time : ComputableInPolyTime fuel encInput encUnary := by
  have hb := (D_time.unary_add' N_time).unary_mul' N_time
  exact (N_time.unary_mul' ((ComputableInPolyTime.unary_pow 2).comp hb)).unary_add' (.const 1)

@[fun_prop] theorem D_binary_time : ComputableInPolyTime D encInput encNat :=
  ComputableInPolyTime.intBin_natAbs.comp
    (ComputableInPolyTime.intBin_natCast_unary.comp D_time)

@[fun_prop] theorem start_time : ComputableInPolyTime start encInput encState := by
  have ht := (ComputableInPolyTime.snd encNames (encProd encTable encTable)).snd'
  have he := ComputableInPolyTime.fst encInput encRow
  have hd := ComputableInPolyTime.intBin_natCast_unary.comp (D_time.comp he)
  exact (ComputableInPolyTime.mapWithInput (f := fun _ _ => (0 : ℤ)) ht (.const _)).prod
    (ComputableInPolyTime.mapWithInput (f := fun I _ => (D I : ℤ)) ht hd)

@[fun_prop] theorem lower_time : ComputableInPolyTime lower Face.encVec Face.encVec := by
  have ht : ComputableInPolyTime (fun z : ℤ => max (z - 1) 0) encIntBin encIntBin := by
    simp only [Int.max_def]
    fun_prop
  exact ht.map

@[fun_prop] theorem step_time :
    ComputableInPolyTime (fun z : Input × State => step z.1 z.2)
      (encProd encInput encState) encState := by
  have hi := ComputableInPolyTime.fst encInput encState
  have hs := ComputableInPolyTime.snd encInput encState
  have hp := hs.fst'.prod (D_binary_time.comp hi)
  have hr := Face.cutSep_polytime.comp ((hi.prod (.const 2)).prod hp)
  have hb := ComputableInPolyTime.intBin_lt' (Face.slack_polytime.comp (hr.prod hp)) (.const 0)
  have h1 := ComputableInPolyTime.const (encIn := encProd encInput encState)
    (encOut := encIntBin) 1
  have hc := Face.combine_polytime.comp ((hs.fst'.prod hr.fst').prod (h1.prod h1))
  have hl := ComputableInPolyTime.intBin_le' (ComputableInPolyTime.intBin_sum.comp hs.fst')
    (ComputableInPolyTime.intBin_sum.comp hs.snd')
  have ht := hb.ite (hc.prod hs.snd') ((lower_time.comp hs.fst').prod (hl.ite hs.fst' hs.snd'))
  simpa only [step,Function.comp_apply,decide_eq_true_eq] using! ht

private theorem get_default {v : Face.Vec} {b : ℕ}
    (h : ∀ z ∈ v, 0 ≤ z ∧ z ≤ (b : ℤ)) (i : ℕ) :
    0 ≤ v.getD i 0 ∧ v.getD i 0 ≤ (b : ℤ) := by
  by_cases hi : i < v.length
  · simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using
      h _ (List.getElem_mem hi)
  · simp [List.getD,hi]

variable (I : Input)

/-- Both vectors stay in the coordinate interval from zero to the initial
denominator plus the number of steps. The input need not be valid. -/
theorem iterate_bounds (n : ℕ) :
    let s := (step I)^[n] (start I)
    s.1.length = I.2.2.length ∧ s.2.length = I.2.2.length ∧
    (∀ z ∈ s.1, 0 ≤ z ∧ z ≤ (↑(D I + n) : ℤ)) ∧
    (∀ z ∈ s.2, 0 ≤ z ∧ z ≤ (↑(D I + n) : ℤ)) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    let s := (step I)^[n] (start I)
    obtain ⟨hl,hr,hu,hv⟩ := ih
    have hu' (z : ℤ) (hz : z ∈ s.1) : 0 ≤ z ∧ z ≤ (↑(D I + (n + 1)) : ℤ) := by
      have := hu z hz
      omega
    have hv' (z : ℤ) (hz : z ∈ s.2) : 0 ≤ z ∧ z ≤ (↑(D I + (n + 1)) : ℤ) := by
      have := hv z hz
      omega
    have hrow (z : ℤ) (hz : z ∈ (Face.cutSep I 2 (s.1,D I)).1) :
        0 ≤ z ∧ z ≤ (↑(1 : ℕ) : ℤ) := by
      rcases cutSep_small I s.1 z hz with rfl | rfl <;> decide
    dsimp only
    rw [Function.iterate_succ_apply']
    dsimp only [step]
    split
    · refine ⟨(Face.combine_length ..).trans hl,hr,?_,hv'⟩
      intro z hz
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
      have h₁ := get_default hu i
      have h₂ := get_default hrow i
      simp only [one_mul]
      dsimp only [s] at h₂
      omega
    · have hlow (z : ℤ) (hz : z ∈ lower s.1) :
          0 ≤ z ∧ z ≤ (↑(D I + (n + 1)) : ℤ) := by
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
        have := hu w hw
        omega
      split
      · exact ⟨(List.length_map _).trans hl,hl,hlow,hu'⟩
      · exact ⟨(List.length_map _).trans hl,hr,hlow,hv'⟩

private def vecBound : ℕ := N I * (2 * (D I + fuel I + 1) + 1)

private theorem vecBound_poly : PolyBounded (fun J => (encInput J).length) vecBound := by
  have hn := N_time.polyBounded_length
  have hd := D_time.polyBounded_length
  have hf := fuel_time.polyBounded_length
  simp only [encUnary_apply,List.length_replicate] at hn hd hf
  exact hn.mul (((PolyBounded.const 2).mul ((hd.add hf).add (.const 1))).add (.const 1))

private theorem state_bound (i : ℕ) (hi : i ≤ fuel I) :
    (encState ((step I)^[i] (start I))).length ≤ 2 * vecBound I + 1 + vecBound I := by
  have bound (v : Face.Vec) (hl : v.length = I.2.2.length)
      (hz : ∀ z ∈ v, 0 ≤ z ∧ z ≤ (↑(D I + i) : ℤ)) :
      (Face.encVec v).length ≤ vecBound I := by
    refine (length_encList_le encIntBin v (b := D I + fuel I + 1) ?_).trans
      (Nat.mul_le_mul_right _ (show v.length ≤ N I by rw [N,hl]; omega))
    intro z hv
    rw [length_encIntBin]
    have := hz z hv
    exact Nat.succ_le_succ ((Nat.size_le_self _).trans (by omega))
  obtain ⟨hl,hr,hu,hv⟩ := iterate_bounds I i
  simp only [encState,length_encProd]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bound _ hl hu)) _)
    (bound _ hr hv)

@[fun_prop] theorem approx_time : ComputableInPolyTime approx encInput Face.encPoint := by
  have hb := (((PolyBounded.const 2).mul vecBound_poly).add (.const 1)).add vecBound_poly
  have hw := ComputableInPolyTime.iterateWith (step := step)
    (ComputableInPolyTime.id' (encIn := encInput)) fuel_time start_time step_time hb state_bound
  exact hw.snd'.prod D_binary_time

end MAP.Backend.Grid
