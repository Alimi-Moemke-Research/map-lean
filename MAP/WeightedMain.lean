/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedDistribution
public import MAP.WeightedLeaves
public import MAP.WeightedPairs
public import MAP.WeightedComponents
public import MAP.WeightedCompact
public import MAP.BoundedRound

/-!
# Weighted half-integral rounding and bounded prices

These theorems concern existence and support size. No complexity bound
for extracting the witnesses is asserted. The fixed graph may be
arbitrary and the label types may describe parallel edges.
-/

@[expose] public section
namespace MAP.Weighted
open Finset MAP.Half

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E)

/-- Simultaneous connectivity and pair coverage with all marginals one half. -/
theorem connected_law (hs : HalfSafe G) :
    ∃ (I : Type) (s : Finset I) (μ : I → ℝ) (T : I → Finset E),
      s.card ≤ Fintype.card E + 1 ∧ ConnectedLaw G s μ T := by
  obtain ⟨K,hk,hd,hm⟩ := pairs_matching G hs
  obtain ⟨r,hr,hhalf,hconn⟩ := exists_rank G hs
  obtain ⟨I,s,μ,T,hcard,hp,ht,he,hc,hh⟩ := pair_decomposition_sparse r K hr hhalf hk hd
  exact ⟨I,s,μ,T,hcard,hp,ht,he,fun i hi => hconn (T i) (hc i hi),
    fun i hi => hm (T i) (hh i hi)⟩

/-- At each leaf choose a connected outcome and then a uniform color. -/
theorem leaf_bound (N : ℕ) : LeafBound (13 / 16) N ((N + 1) * 8) := by
  intro V F E _ _ _ _ _ G hN hs hl
  obtain ⟨I,s,μ,T,hcard,h⟩ := connected_law G hs
  exact (h.augment_law hs hl).mono (Nat.mul_le_mul_right _ (by unfold size at hN; omega))

/-- A distribution on feasible augmentations by the half-links, with
exact marginal 13/16 on each link and support at most |E| + 1. -/
theorem weighted_law (hs : HalfSafe G) :
    HasLaw G (13 / 16) (Fintype.card E + 1) :=
  ((leaf_bound (size G)).reduce le_rfl hs).compress

/-- On the supplied vector, the unit labels have marginal one, the
half-links have marginal 13/16, and the zero labels have marginal zero. -/
theorem weighted_half_law (x : E → ℝ) (hx : G.LPFeasible x) (hh : HalfIntegral x) :
    ∃ (I : Type) (s : Finset I) (μ : I → ℝ) (L : I → Finset E),
      s.card ≤ (halves x).card + 1 ∧ Law G (probabilities x (13 / 16)) s μ L :=
  (weighted_law _ (normalized_safe G x hx hh)).decode

/-- The factor 13/8 for nonnegative costs and a supplied half-integral
solution. Neither optimality nor basicness is required. -/
theorem weighted_half_integral (x : E → ℝ) (hx : G.LPFeasible x) (hh : HalfIntegral x)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ Q : Finset E, G.Feasible Q ∧ (∑ e ∈ Q, c e) ≤ 13 / 8 * ∑ e, c e * x e :=
  (leaf_bound (size G)).weighted_half G x hx hh c hc

/-- Bounded prices on an instance without mandatory edges, measured
against any feasible vector of the boxed cut relaxation. -/
theorem bounded_prices (x c : E → ℝ) (r : V) (hf : IsEmpty F)
    (hx : G.LPFeasible x) {R : ℝ} (hR : 1 ≤ R) (hc : ∀ e, 1 ≤ c e ∧ c e ≤ R) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (∑ e ∈ Q, c e) ≤ (2 - 6 / (13 * R + 9)) * ∑ e, c e * x e :=
  BoundedPrices.bounded_round_of_leaf G x c r hf hx hR hc (leaf_bound (size G))

end MAP.Weighted
