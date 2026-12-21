/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceCore
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith

/-!
# Exact arithmetic on scaled integer vectors -/

@[expose] public section
namespace MAP.Backend.Face

open Finset Mathlib.Tactic.Matrix Turing.MultiTapeTM

@[fun_prop] theorem dot_polytime :
    ComputableInPolyTime (fun x : Vec × Vec => dot x.1 x.2)
      (encProd encVec encVec) encIntBin := by
  exact ComputableInPolyTime.listDotProduct.comp
    (((ComputableInPolyTime.length encIntBin).comp
      (ComputableInPolyTime.fst encVec encVec)).prod ComputableInPolyTime.id')

@[fun_prop] theorem slack_polytime :
    ComputableInPolyTime (fun x : Row × Point => slack x.1 x.2)
      (encProd encRow encPoint) encIntBin := by
  unfold slack
  fun_prop

@[fun_prop] theorem norm_polytime : ComputableInPolyTime norm encVec encNat := by
  unfold norm
  fun_prop

@[fun_prop] theorem combine_polytime :
    ComputableInPolyTime (fun x : (Vec × Vec) × ℤ × ℤ => combine x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encVec encVec) (encProd encIntBin encIntBin)) encVec := by
  unfold combine
  fun_prop

@[fun_prop] theorem move_polytime :
    ComputableInPolyTime (fun x : (Point × Vec) × ℕ × ℤ => move x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd (encProd encPoint encVec) (encProd encNat encIntBin)) encPoint := by
  have l := ComputableInPolyTime.fst (encProd encPoint encVec) (encProd encNat encIntBin)
  have r := ComputableInPolyTime.snd (encProd encPoint encVec) (encProd encNat encIntBin)
  have h := combine_polytime.comp
    ((l.fst'.fst'.prod l.snd').prod ((ComputableInPolyTime.intBin_natCast.comp r.fst').prod r.snd'))
  exact h.prod (by fun_prop)

end MAP.Backend.Face
