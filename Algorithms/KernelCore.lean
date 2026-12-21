/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination

/-!
# An integral direction for a system of homogeneous equations

The input gives the number of columns separately to allow the empty system.
The zero-dimensional kernel is represented by the empty list. Otherwise we
clear denominators in the first vector of the computed rational basis.
-/

@[expose] public section
namespace MAP.Backend.Face

open Cslib.LinearAlgebra

def kernelTable (n : ℕ) (rs : List (List ℤ)) : RatTable :=
  ⟨rs.length,n,rs.map (List.map fun t : ℤ => (t : ℚ))⟩

def kernelVec (n : ℕ) (rs : List (List ℤ)) : List ℤ :=
  clearRow ((ratKernelBasis (kernelTable n rs)).headD [])

end MAP.Backend.Face
