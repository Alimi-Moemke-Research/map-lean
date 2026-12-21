/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestPaths
public import MAP.ForestScales

/-! # Branching and paid incidences at internal vertices -/

@[expose] public section
namespace MAP.Forest

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] (G : Network V F E)

/-- The set S of links between terminals. -/
def terminalLinks : Finset E :=
  univ.filter fun e => ∀ v ∈ G.paid e, v ∈ terminals G

/-- The complementary set B of links meeting internal vertices. -/
def internalLinks [DecidableEq E] : Finset E := univ \ terminalLinks G

/-- The branching excess D. -/
def branching : ℕ := ∑ v, (degree G v - 2)

/-- The total fractional paid degree z of internal vertices. -/
noncomputable def internalMass (x : E → ℝ) : ℝ :=
  ∑ v ∈ univ \ terminals G, ∑ e ∈ edgeCut G.paid {v}, x e

end MAP.Forest
