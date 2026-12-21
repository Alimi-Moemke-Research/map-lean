/- SPDX-License-Identifier: Apache-2.0 -/
module

public import JainLoop
public import JainGrowth
public import FaceTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Polynomial time for iterative rounding

The separation parameters for each walk include the initial point of
that walk. The outer loop applies the walk and rounding once per original
coordinate, then extracts the labels whose final coordinates equal one.
-/

@[expose] public section
namespace MAP.Backend.Face

open Turing.MultiTapeTM

@[fun_prop] theorem pinned_time :
    ComputableInPolyTime (fun x : Job × Point => pinned x.1 x.2)
      (encProd encJob encPoint) encPoint := by
  have hj := ComputableInPolyTime.fst encJob encPoint
  have hp := ComputableInPolyTime.snd encJob encPoint
  have hz := hj.fst'.prod hp
  have h := (run_polytime (enc := encFrozen) freeze freeze_polytime).comp
    ((hz.prod (frozenLimit_polytime.comp hz)).prod (hj.snd'.prod hp))
  simpa only [pinned,frozenLimit,Function.comp_apply] using! h

@[fun_prop] theorem up_time :
    ComputableInPolyTime (fun x : ℕ × ℤ => up x.1 x.2)
      (encProd encNat encIntBin) encIntBin := by
  unfold up
  fun_prop

@[fun_prop] theorem roundUp_time : ComputableInPolyTime roundUp encPoint encPoint := by
  unfold roundUp
  fun_prop

@[fun_prop] theorem roundStep_time :
    ComputableInPolyTime (fun x : Job × Point => roundStep x.1 x.2)
      (encProd encJob encPoint) encPoint :=
  roundUp_time.comp pinned_time

@[fun_prop] theorem chosen_time :
    ComputableInPolyTime (fun x : Table × Point => chosen x.1 x.2)
      (encProd encTable encPoint) encNames := by
  unfold chosen
  fun_prop

@[fun_prop] theorem integral_time :
    ComputableInPolyTime (fun x : Job × Point => integral x.1 x.2)
      (encProd encJob encPoint) encPoint := by
  obtain ⟨f,hf,hbound⟩ := integral_bounded
  have hj := ComputableInPolyTime.fst encJob encPoint
  have hp := ComputableInPolyTime.snd encJob encPoint
  have hn := (ComputableInPolyTime.length encIntBin).comp hp.fst'
  exact ComputableInPolyTime.iterateWith (step := roundStep) hj hn hp roundStep_time
    (PolyBounded.of_polynomiallyBounded_comp hf hp.polyBounded_length)
    (fun x i hi => hbound x.1 x.2 i hi)

@[fun_prop] theorem jain_time : ComputableInPolyTime jain (encProd encJob encPoint) encNames := by
  have hj := ComputableInPolyTime.fst encJob encPoint
  have h := chosen_time.comp (hj.fst'.fst'.snd'.snd'.prod integral_time)
  exact h

end MAP.Backend.Face
