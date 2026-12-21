/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestLiftFree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Lifting a solution of a compressed free forest

Tightness of the singleton bounds forces all positive paid labels to
survive. Conversely, a cut of the original graph either induces a
nontrivial terminal cut or has a shore avoiding all terminals. In the
latter case its free capacity is positive and even.
-/

@[expose] public section
namespace MAP.Forest.Compression

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.Contraction

variable {V F E W F' E' : Type} [Fintype V] [Fintype F] [DecidableEq V]
    {G : Network V F E} {H : Network W F' E'} {π : W ↪ V} {ι : E' ↪ E}
    (h : Compression G H π ι)

include h

theorem order [Fintype W] (hf : PathForest G) (n : 2 ≤ Fintype.card V) :
    2 ≤ Fintype.card W := by
  have ht : (univ : Finset W).map π = terminals G := by
    ext v
    simpa only [mem_map,mem_univ,true_and] using h.vertices v
  rw [← card_univ,← card_map π,ht]
  by_contra! hsmall
  have hall : terminals G = univ := by
    refine eq_univ_of_forall (fun v => ?_)
    obtain ⟨K,hK,hv⟩ := part_exists G v
    have hc : (ends G K).card < 2 := lt_of_le_of_lt (card_le_card inter_subset_right) hsmall
    rw [hf.ends_card hK] at hc
    have h1 : K.card = 1 := by split at hc <;> first | assumption | omega
    exact mem_terminals.mpr (by rw [hf.1.singleton_degree hK h1 hv]; decide)
  rw [hall,card_univ] at hsmall
  exact hsmall.not_ge n

variable [Fintype E] {x : E → ℝ}

theorem paid_support (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (hval : ∑ e, x e = (Fintype.card V : ℝ) - Fintype.card F) :
    ∀ e, 0 < x e → ∃ d, ι d = e :=
  fun e he => h.paid e fun _ hv => positive_terminal n hx hval he hv

variable [Fintype E']

theorem sum_weights (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (hval : ∑ e, x e = (Fintype.card V : ℝ) - Fintype.card F) :
    (∑ e, x (ι e)) = ∑ e, x e := by
  rw [← sum_map]
  apply sum_subset (subset_univ _)
  intro e _ hn
  refine le_antisymm (le_of_not_gt fun hp => ?_) (hx.1 e).1
  obtain ⟨d,rfl⟩ := h.paid_support n hx hval e hp
  exact hn ((mem_map' ι).mpr (mem_univ _))

variable [Fintype W] [Fintype F'] [DecidableEq W]

theorem lpFeasible (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (hval : ∑ e, x e = (Fintype.card V : ℝ) - Fintype.card F) :
    H.LPFeasible (fun e => x (ι e)) :=
  h.lpFeasible_of_support hx (h.paid_support n hx hval)

theorem isInstance [DecidableEq E'] (hf : PathForest G)
    (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (hval : ∑ e, x e = (Fintype.card V : ℝ) - Fintype.card F) :
    H.IsInstance := by
  refine ⟨h.order hf n,h.freeMatching hf,fun A hA => ?_⟩
  rw [inter_univ]
  exact (H.support_feasible (h.lpFeasible n hx hval) A hA).trans
    (Nat.add_le_add (Nat.le_refl _) (card_le_card inter_subset_left))

theorem lift [DecidableEq E] [DecidableEq E'] (hf : PathForest G)
    {P : Finset E'} (hp : H.Feasible P) : G.Feasible (P.map ι) := by
  intro S hS
  by_cases hn : (Contraction.lift π S).Nonempty
  · by_cases hu : Contraction.lift π S = univ
    · have hd : Disjoint Sᶜ (terminals G) := by
        refine disjoint_right.mpr fun v hv hv' => ?_
        obtain ⟨a,rfl⟩ := (h.vertices v).mpr hv
        exact mem_compl.mp hv' ((mem_lift π).mp (hu.symm ▸ mem_univ a))
      have hc := hf.no_terminals Sᶜ (isNonTrivialCut_compl hS).1 hd
      rw [edgeCut_compl] at hc
      exact hc.trans (Nat.le_add_right _ _)
    · rw [← h.paid_cut_map,card_map]
      exact (hp _ ⟨hn,hu⟩).trans (Nat.add_le_add (h.free_lift_le hf S) (Nat.le_refl _))
  · have hd : Disjoint S (terminals G) := by
      refine disjoint_right.mpr fun v hv hv' => ?_
      obtain ⟨a,rfl⟩ := (h.vertices v).mpr hv
      exact hn ⟨a,(mem_lift π).mpr hv'⟩
    exact (hf.no_terminals _ hS.1 hd).trans (Nat.le_add_right _ _)

end MAP.Forest.Compression
