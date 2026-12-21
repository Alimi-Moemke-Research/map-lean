/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedShortReduction
public import MAP.WeightedShortPairs
public import MAP.WeightedThreeLaw
public import MAP.WeightedComponents
public import MAP.WeightedCompact

/-!
# Weighted rounding at factor 8/5

It suffices that the specified split recursion ends in networks whose
weak vertices induce no odd cycle of length at least five. At a terminal
network, the pairing produces separated special vertices. The three-of-five
coloring then gives all marginals four fifths.
-/

@[expose] public section
namespace MAP.Weighted
open Finset MAP.Half

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E}

theorem separated_law (hs : HalfSafe G) (hl : Leaf G)
    {K : Finset (Finset E)} (hk : ∀ A ∈ K, A.card = 2)
    (hd : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → Disjoint A B)
    (hm : ∀ T : Finset E, (∀ A ∈ K, (A ∩ T).Nonempty) → Separated G T) :
    HasLaw G (4 / 5) (Fintype.card E + 1) := by
  obtain ⟨r,hr,hhalf,hconn⟩ := exists_rank G hs
  obtain ⟨I,s,μ,T,_,hp,ht,he,hc,hh⟩ := pair_decomposition_sparse r K hr hhalf hk hd
  have hsep : ∀ i ∈ s, Separated G (T i) := fun i hi => hm (T i) (hh i hi)
  have h : ConnectedLaw G s μ T :=
    ⟨hp,ht,he,fun i hi => hconn (T i) (hc i hi),fun i hi => (hsep i hi).1⟩
  exact (Three.augment_law hs hl h hsep).compress

/-- For any such split recursion the resulting law has support at most
one more than the number of half-links. -/
theorem ShortLeaves.law (h : ShortLeaves G) (hs : HalfSafe G) :
    HasLaw G (4 / 5) (Fintype.card E + 1) := by
  apply h.reduce hs
  intro V F E _ _ _ _ _ G hs hl hg
  obtain ⟨K,hk,hd,hm⟩ := pairs_separated G hs hg
  exact separated_law hs hl hk hd hm

theorem short_half_law (x : E → ℝ) (hx : G.LPFeasible x) (hh : HalfIntegral x)
    (h : ShortLeaves (normalized G x)) :
    ∃ (I : Type) (s : Finset I) (μ : I → ℝ) (L : I → Finset E),
      s.card ≤ (halves x).card + 1 ∧ Law G (probabilities x (4 / 5)) s μ L :=
  (h.law (normalized_safe G x hx hh)).decode

/-- The factor 8/5 applies to the original vector. Its unit labels are
fixed during the split recursion. -/
theorem short_half_integral (x : E → ℝ) (hx : G.LPFeasible x) (hh : HalfIntegral x)
    (h : ShortLeaves (normalized G x)) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ Q : Finset E, G.Feasible Q ∧ (∑ e ∈ Q, c e) ≤ 8 / 5 * ∑ e, c e * x e :=
  round_four_fifths x hh (h.law (normalized_safe G x hx hh)) c hc

end MAP.Weighted
