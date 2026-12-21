/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SavingRecursion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Ear bound after contraction

Every endpoint of a surviving free label has singleton fibre. The
quotient therefore retains a matching, and the sum of eligible singleton
excesses is bounded by the original sum of singleton excesses.
-/

@[expose] public section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph MAP.Endpoint MAP.Contraction

set_option synthInstance.maxSize 1024

variable {V F E W : Type} [Fintype V] [Fintype F] [Fintype E] [Fintype W]
    [DecidableEq V] [DecidableEq W] [DecidableEq E] (G : Network V F E) (z : E → ℝ)
    (q : V → W)

omit [Fintype E] [Fintype V] [Fintype W] [DecidableEq E] in
private theorem matching (hm : G.FreeMatching)
    (hl : ∀ f : Live G.free q, ∀ v ∈ G.free f.val, ∀ u, q u = q v → u = v) :
    (G.contract q).FreeMatching := by
  intro w
  apply card_le_one.mpr
  intro f hf g hg
  obtain ⟨u,hu,hu'⟩ := Sym2.mem_map.mp (mem_incidence.mp hf).1
  obtain ⟨v,hv,hv'⟩ := Sym2.mem_map.mp (mem_incidence.mp hg).1
  obtain rfl := hl g v hv u (hu'.trans hv'.symm)
  exact Subtype.ext (card_le_one.mp (hm u) f.val
    (mem_incidence.mpr ⟨hu,G.free_loopless _⟩) g.val
    (mem_incidence.mpr ⟨hv,G.free_loopless _⟩))

omit [DecidableEq E] in
private theorem eligible_excess (hV : 2 ≤ Fintype.card V) (hb : G.CutBounds z)
    (hq : Function.Surjective q)
    (hl : ∀ f : Live G.free q, ∀ v ∈ G.free f.val, ∀ u, q u = q v → u = v)
    (A : Finset (G.contract q).Block) (hm : (G.contract q).FreeMatching)
    (o : Orientation (G.contract q)) [DecidableEq F] :
    remaining (G.contract q) A hm o (fun e => z e.val) ∅ ≤ ∑ v, G.excess z v := by
  let B := eligible (G.contract q) A hm o ∅
  have hfibre (v : V) (hv : v ∈ lift q B) (u : V) (hu : q u = q v) : u = v := by
    obtain ⟨f,hf⟩ := (mem_filter.mp ((mem_lift q).mp hv)).2.1
    obtain ⟨a,ha,he⟩ := Sym2.mem_map.mp hf
    exact (hl f a ha u (hu.trans he.symm)).trans (hl f a ha v he.symm).symm
  have heq : (∑ v ∈ lift q B, G.excess z v) =
      remaining (G.contract q) A hm o (fun e => z e.val) ∅ := by
    refine sum_bij (fun v _ => q v) (fun _ hv => (mem_lift q).mp hv)
      (fun u _ v hv h => hfibre v hv u h) ?_ ?_
    · intro w hw
      obtain ⟨v,rfl⟩ := hq w
      exact ⟨v,(mem_lift q).mpr hw,rfl⟩
    · intro v hv
      have he : lift q {q v} = {v} := by
        ext u
        rw [mem_lift,mem_singleton,mem_singleton]
        exact ⟨hfibre v hv u,congrArg q⟩
      simp only [Network.excess,Network.contract,card_edgeCut,sum_edgeCut,he]
  rw [← heq]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => G.excess_nonneg hV hb v)

/-- The ear estimate charges only original degree slack, even when the
quotient itself has much larger slack. -/
theorem ear (G : Network V F E) (z : E → ℝ) (hi : G.IsInstance) (hz : ∀ e, 0 ≤ z e)
    (hb : G.CutBounds z) (q : V → W) (hq : Function.Surjective q)
    (hl : ∀ f : Live G.free q, ∀ v ∈ G.free f.val, ∀ u, q u = q v → u = v) :
    ∃ Q, (G.contract q).Feasible Q ∧
      (Q.card : ℝ) ≤ (Fintype.card W : ℝ) - Fintype.card (Live G.free q) +
        (∑ e : Live G.paid q, z e.val) / 2 +
        ((∑ e, z e) - (Fintype.card V - (Fintype.card F : ℝ))) := by
  classical
  have hm := matching G q hi.2.1 hl
  have he : (Fintype.card W : ℝ) - Fintype.card (Live G.free q) =
      Fintype.card (G.contract q).Block := by
    apply sub_eq_iff_eq_add.mpr
    rw [← Nat.cast_add,(G.contract q).card_block_add_free hm]
  rw [he]
  by_cases hw : 2 ≤ Fintype.card W
  · have hfull : (G.contract q).Feasible univ := by
      simpa [retain] using G.feasible_contract q hq hi.2.2
    have hi' : (G.contract q).IsInstance := ⟨hw,hm,hfull⟩
    obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card W by omega)
    obtain ⟨o⟩ := orientation_exists (G.contract q) hm
    obtain ⟨Q,hf,hcost⟩ := Saving.recurse 0 zero_le_one _ (G.contract q) hi' r o
      (fun e => z e.val) (fun e => hz _) (G.cutBounds_contract q hq hb) le_rfl
    have hs := eligible_excess G z q hi.1 hb hq hl {(G.contract q).blockOf hm r} hm o
    rw [G.sum_excess] at hs
    refine ⟨Q,hf,?_⟩
    linarith only [hs,hcost]
  · refine ⟨∅,?_,?_⟩
    · intro S hS
      obtain ⟨u,hu⟩ := hS.1
      have heq := Fintype.card_le_one_iff.mp (show Fintype.card W ≤ 1 by omega)
      exact (hS.2 (eq_univ_of_forall (fun v => heq u v ▸ hu))).elim
    · rw [card_empty,Nat.cast_zero]
      exact add_nonneg (add_nonneg (Nat.cast_nonneg _)
        (div_nonneg (sum_nonneg fun e _ => hz _) (by norm_num)))
        (sub_nonneg.mpr (G.degree_bound hi.1 hb))

end MAP.CycleJoin
