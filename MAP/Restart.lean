/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RestartMap
public import MAP.RevExchangeCertificate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A saved flexibility operation by changing the initial root

For the first charge set, any one of its genuine pairs can serve as the
new root. Every charged vertex then projects to an initially exposable
point. We include the full excess at the new root when accounting for
the charge, so every completed run at this root saves one operation.
-/

@[expose] public section
namespace MAP.Endpoint

open Finset MAP.Separator MAP.Flexibility MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} (G : Network V F E) (A : Finset G.Block)
    [DecidableEq V] [DecidableEq F] [Fintype F] (hm : G.FreeMatching)
    (o : Orientation G) [Fintype V] [Fintype E]
    {D : Finset (Finset (Point G A))} {B : Finset (Point G A)}
    {b : Point G A} {r : G.Block} {x : E → ℝ} {S : Finset F}

/-- The first charge set maps injectively into the initially exposable
set after selecting the block of one charged vertex as the new root. -/
theorem restart_gain
    (hc : ChargeSet (graph G A hm o ∅) (matching G A) none D B)
    (hb : b ∈ B) (htag : tag G A b = some r) :
    Set.InjOn (collapse G A {r}) (↑B : Set (Point G A)) ∧
    B.image (collapse G A {r}) ⊆ gallaiD (graph G {r} hm o ∅) := by
  let J := graph G A hm o ∅
  let H := confined D (neighborhood J) B
  let W := B ∪ H.biUnion id
  have hout : none ∉ W := hc.root_outside (matching_misses_root G A)
  obtain ⟨f,hf⟩ := hc.assignment
  obtain ⟨u,hu,hpair⟩ := hf ⟨b,hb⟩
  have hU := (f ⟨b,hb⟩).property
  have huD : u ∈ gallaiD J :=
    (mem_inducedCompFinsets_props J _ (hc.components (mem_filter.mp hU).1)).subset hu
  have huB : u ∉ B := disjoint_left.mp hc.fresh huD
  have hsub : B ⊆ W.erase u := fun _ h => mem_erase.mpr
    ⟨fun he => huB (he ▸ h),mem_union_left _ h⟩
  have hi := restart_inj G A hpair htag hout
  refine ⟨fun _ hp _ hq => hi (hsub hp) (hsub hq),?_⟩
  intro p hp
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  have cert := RevExchange.certify_charge hc (matching_ok G A hm o ∅)
    (matching_card G A) (matching_misses_root G A)
  obtain ⟨P,hP,hcov⟩ := cert.mate a ha b hb u hpair
  exact restart_exposed G A hm o hpair htag hout hc.closed (mem_union_left _ hb)
    (mem_union_left _ ha) (fun h => huB (h ▸ ha)) hP hcov

/-- The full aggregated excess includes all the weight available to
charge operations, even when the point is the root. -/
theorem weight_le_aggregate (hV : 2 ≤ Fintype.card V) (hx : G.CutBounds x) (p : Point G A) :
    weight G A hm o x p ≤ Contraction.aggregate (project G A hm o) (G.excess x) p := by
  unfold weight
  split
  · exact Contraction.aggregate_nonneg _ (G.excess_nonneg hV hx) p
  · exact le_rfl

/-- Two units of excess are already present in the initial exposable set
after restarting. The new root itself can carry part of that excess. -/
theorem restart_initial (ha : A.Nonempty)
    (hc : ChargeSet (graph G A hm o ∅) (matching G A) none D B)
    (hb : b ∈ B) (htag : tag G A b = some r)
    (hV : 2 ≤ Fintype.card V) (hx : G.LPFeasible x) :
    2 ≤ ∑ q ∈ gallaiD (graph G {r} hm o ∅),
      Contraction.aggregate (project G {r} hm o) (G.excess x) q := by
  obtain ⟨hi,hsub⟩ := restart_gain G A hm o hc hb htag
  have hn := G.excess_nonneg hV hx.2
  refine le_trans (charge G A hm o ha hx hc) (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg hsub
      (fun q _ _ => Contraction.aggregate_nonneg (project G {r} hm o) hn q)))
  rw [sum_image hi]
  refine sum_le_sum fun p hp => (weight_le_aggregate G A hm o hV hx.2 p).trans ?_
  have hp0 : p ≠ none := fun h =>
    hc.root_outside (matching_misses_root G A) (mem_union_left _ (h ▸ hp))
  unfold Contraction.aggregate
  apply sum_le_sum_of_subset_of_nonneg _ (fun v _ _ => hn v)
  intro v hv
  obtain ⟨hu,hp'⟩ := mem_filter.mp hv
  have hv0 : project G A hm o v ≠ none := fun h => hp0 (hp'.symm.trans h)
  exact mem_filter.mpr ⟨hu,(restart_project G A {r} hm o hv0).symm.trans (congrArg _ hp')⟩

/-- Any completed run at a charged pair saves one flexibility operation
relative to the bound by total excess. -/
theorem restart_bound (ha : A.Nonempty)
    (hc : ChargeSet (graph G A hm o ∅) (matching G A) none D B)
    (hb : b ∈ B) (htag : tag G A b = some r)
    (run : Run (graph G {r} hm o) (matching G {r}) none ∅ S)
    (hV : 2 ≤ Fintype.card V) (hx : G.LPFeasible x) :
    (S.card : ℝ) + 1 ≤ (∑ e, x e) - (Fintype.card G.Block : ℝ) := by
  let w := Contraction.aggregate (project G {r} hm o) (G.excess x)
  have hn : ∀ q, 0 ≤ w q := Contraction.aggregate_nonneg _ (G.excess_nonneg hV hx.2)
  have hinit : 2 ≤ ∑ q ∈ gallaiD (graph G {r} hm o ∅), w q :=
    restart_initial G A hm o ha hc hb htag hV hx
  have hr := run.charge_bound w hn (fun _ _ _ h => le_trans
    (charge G {r} hm o (singleton_nonempty _) hx h)
    (sum_le_sum fun p _ => weight_le_aggregate G {r} hm o hV hx.2 p))
  rw [card_empty,Nat.cast_zero,mul_zero,zero_add] at hr
  have hlast : (∑ q ∈ gallaiD (graph G {r} hm o S), w q) ≤ ∑ q, w q :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _ => hn q)
  have htotal : (∑ q, w q) = 2 * (∑ e, x e) - 2 * (Fintype.card G.Block : ℝ) := by
    have he : (Fintype.card V : ℝ) - (Fintype.card F : ℝ) = Fintype.card G.Block := by
      apply sub_eq_iff_eq_add.mpr
      rw [← Nat.cast_add,G.card_block_add_free hm]
    unfold w
    rw [Contraction.sum_aggregate,G.sum_excess,he]
  linarith only [hinit,hr,hlast,htotal]

/-- A nonterminal first state supplies a genuine free pair that works
as a root simultaneously for all runs and all feasible LP vectors.
No perfectness assumption on the initial free matching is needed. -/
theorem restart_exists [DecidableEq E] (ha : A.Nonempty) (hfull : G.Feasible univ)
    (hn : ¬ IsFactorCritical (graph G A hm o ∅)) (hV : 2 ≤ Fintype.card V) :
    ∃ f : F, ∀ S : Finset F,
      Run (graph G {.inl f} hm o) (matching G {.inl f}) none ∅ S →
      ∀ x : E → ℝ, G.LPFeasible x →
        (S.card : ℝ) + 1 ≤ (∑ e, x e) - (Fintype.card G.Block : ℝ) := by
  obtain ⟨D,B,hc,_⟩ := RevExchange.charge_set_exists (connected G A hm o ∅ ha hfull) hn
    (matching_ok G A hm o ∅) (matching_card G A) (matching_misses_root G A)
  obtain ⟨b,hb⟩ := hc.minimal.nonempty
  have hnf := separator_inflexible G A hm o (hc.separator hb)
  obtain ⟨f,htag⟩ : ∃ f : F, tag G A b = some (.inl f) := by
    rcases he : tag G A b with _ | (f|v)
    · rw [he] at hnf
      exact (hnf trivial).elim
    · exact ⟨f,rfl⟩
    · rw [he] at hnf
      exact (hnf trivial).elim
  exact ⟨f,fun _ run _ => restart_bound G A hm o ha hc hb htag run hV⟩

end MAP.Endpoint
