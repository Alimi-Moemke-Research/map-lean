/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WeightedData
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-time weighted cut and attachment queries

Both queries scan the entire list of edges, retaining one summand per row.
The capacities and the resulting sum use binary encoding throughout.
-/

@[expose] public section
namespace MAP.Backend.WCut

open Cslib.Complexity Turing.MultiTapeTM

@[fun_prop] theorem attach_polytime :
    ComputableInPolyTime (fun x : (List WEdge × List ℕ) × ℕ => attach x.1.1 x.1.2 x.2)
      (encProd (encProd (encList encWEdge) encNames) encNat) encNat := by
  unfold attach
  fun_prop

@[fun_prop] theorem capacityList_polytime :
    ComputableInPolyTime (fun x : List WEdge × List ℕ => capacityList x.1 x.2)
      (encProd (encList encWEdge) encNames) encNat := by
  unfold capacityList
  fun_prop

end MAP.Backend.WCut
