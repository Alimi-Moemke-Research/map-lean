/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceWalk
public import FaceContactTime
public import FaceGrowth
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Polynomial time for the walk to a basic point

Each iteration passes the separation oracle its original parameters.
The number of iterations is the length of the initial numerator vector,
and the size estimate applies to every intermediate state.
-/

@[expose] public section
namespace MAP.Backend.Face

open Turing.MultiTapeTM

@[fun_prop] theorem accepts_polytime :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × Vec × Row =>
      accepts x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encUnary encNat) (encProd encVec encRow)) encBool := by
  unfold accepts
  fun_prop

private theorem empty_polytime :
    ComputableInPolyTime (List.isEmpty : Vec → Bool) encVec encBool := by
  fun_prop

variable {α : Type} {enc : α ↪ List Bool} (sep : α → Point → Row)
    (hs : ComputableInPolyTime (fun x : α × Point => sep x.1 x.2)
      (encProd enc encPoint) encRow)
include hs

theorem step_polytime :
    ComputableInPolyTime (fun x : ((α × ℕ) × Vec) × State =>
      step (sep x.1.1.1) x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd enc encNat) encVec) encState) encState := by
  have ha := ComputableInPolyTime.fst (encProd (encProd enc encNat) encVec) encState
  have hp := ComputableInPolyTime.snd (encProd (encProd enc encNat) encVec) encState
  have hn := (ComputableInPolyTime.length encIntBin).comp hp.fst'.fst'
  have hd := direction_polytime.comp (hn.prod (ha.snd'.prod hp.snd'))
  have hr := (contact_polytime sep hs).comp (ha.fst'.fst'.prod (hp.fst'.prod hd))
  have ok := accepts_polytime.comp ((hn.prod ha.fst'.snd').prod (hd.prod hr))
  have hv := advance_polytime.comp ((hp.fst'.prod hd).prod hr)
  have he := (ComputableInPolyTime.cons encVec).comp (hr.fst'.prod hp.snd')
  exact (empty_polytime.comp hd).ite hp (ok.ite (hv.prod he) hp)

/-- A polynomial-time separation oracle suffices for the entire walk. -/
theorem run_polytime :
    ComputableInPolyTime (fun x : (α × ℕ) × Vec × Point =>
      run (sep x.1.1) x.1.2 x.2.1 x.2.2)
      (encProd (encProd enc encNat) (encProd encVec encPoint)) encPoint := by
  obtain ⟨f,hf,hbound⟩ := walk_bounded
  have ha := ComputableInPolyTime.fst (encProd enc encNat) (encProd encVec encPoint)
  have hc := ComputableInPolyTime.snd (encProd enc encNat) (encProd encVec encPoint)
  have hp := hc.snd'
  have hn := (ComputableInPolyTime.length encIntBin).comp hp.fst'
  have hi := hp.prod (ComputableInPolyTime.const (encOut := encList encVec) [])
  have hb := PolyBounded.of_polynomiallyBounded_comp hf
    (ha.snd'.polyBounded_length.add hp.polyBounded_length)
  have h := ComputableInPolyTime.iterateWith
    (step := fun a : (α × ℕ) × Vec => step (sep a.1.1) a.1.2 a.2)
    (ha.prod hc.fst') hn hi (step_polytime sep hs) hb
    (fun x i h => hbound (sep x.1.1) x.1.2 x.2.1 x.2.2 i h)
  exact h.fst'

end MAP.Backend.Face
