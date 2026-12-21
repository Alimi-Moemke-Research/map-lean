/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SavingCycle
public import SavingBuy
public import SavingExit
public import SavingSeparator
public import SavingWeights
public import MAP.SavingStep
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A cycle purchase with a prescribed heavy link

The separator computation identifies a confined shore. We maximize the
numerator over the crossing paid labels. After prescribing the corresponding
edge we can use any perfect matching off the root. The alternating component
through the exit necessarily contains the separator vertex that pays for it.
-/

@[expose] public section
namespace MAP.Backend.Saving

open Finset MAP.Endpoint MAP.Matching MAP.Flexibility MAP.Separator
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Multigraph Cslib.WeightedCut Turing.MultiTapeTM WCut

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 100000

def action (I : Input) (A : List ℕ) (w : Weights) : List ℕ × List ℕ :=
  let exit := heavyExit I A w (chooseShore I A)
  buyCycle I A (prescribed I A exit)

theorem action_time :
    ComputableInPolyTime (fun z : (Input × List ℕ) × Weights => action z.1.1 z.1.2 z.2)
      (encProd (encProd encInput encNames) encWeights) (encProd encNames encNames) := by
  have i := ComputableInPolyTime.fst (encProd encInput encNames) encWeights
  have x := ComputableInPolyTime.snd (encProd encInput encNames) encWeights
  have e := heavyExit_polytime.comp ((i.prod x).prod (chooseShore_polytime.comp i))
  have p := prescribed_polytime.comp (i.prod e)
  have hc := buyCycle_polytime.comp (i.prod p)
  dsimp only [Function.comp_def] at hc
  exact hc

theorem action_sub (I : Input) (A : List ℕ) (w : Weights) :
    (action I A w).2 ⊆ I.2.2.map Prod.fst := (buyCycle_sub I A (prescribed I A (heavyExit I A w (chooseShore I A)))).2

end MAP.Backend.Saving
