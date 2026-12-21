/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.JoinDominantOdd

/-!
# Odd-cut inequalities on one shore

Every label is kept after contraction, including labels that become loops.
The child distribution therefore prescribes all parent marginals.
-/

@[expose] public section
namespace MAP.Join
open Finset Cslib.Multigraph

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def LocalHit (G : E → Sym2 V) (T S : Finset V) (P : Finset E) : Prop :=
  ∀ U : Finset V, U ⊆ S → (U ∩ T).card % 2 = 1 → (edgeCut G U ∩ P).Nonempty

structure LocalLaw (G : E → Sym2 V) (T : Finset V) (x : E → ℝ) (S : Finset V)
    {I : Type} (s : Finset I) (μ : I → ℝ) (L : I → Finset E) : Prop where
  pos : ∀ i ∈ s, 0 < μ i
  total : ∑ i ∈ s, μ i = 1
  feasible : ∀ i ∈ s, LocalHit G T S (L i)
  marginal : ∀ e, (∑ i ∈ s, if e ∈ L i then μ i else 0) = x e

def HasLocalLaw (G : E → Sym2 V) (T : Finset V) (x : E → ℝ) (S : Finset V) : Prop :=
  ∃ (I : Type) (s : Finset I) (μ : I → ℝ) (L : I → Finset E), LocalLaw G T x S s μ L

end MAP.Join
