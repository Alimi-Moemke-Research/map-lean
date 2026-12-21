/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.MainBound
public import MAP.BasicPointCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Augmentation using a prescribed set of paid labels

Apply the graph-only bound to the network whose paid labels are the
members of a feasible set P. The chosen subset of P works for every
feasible vector supported there. Taking P to be the positive support
of one boxed vector gives the support corollary.
-/

@[expose] public section
namespace MAP.Network

open Finset Cslib.Multigraph MAP.BasicPoint

variable {V F E : Type} (G : Network V F E) (P : Finset E)

/-- Delete the paid labels outside P while retaining all free labels. -/
def restrictPaid : Network V F ↥P where
  free := G.free
  paid e := G.paid e.val
  free_loopless := G.free_loopless
  paid_loopless e := G.paid_loopless e.val

/-- Inclusion of the retained labels in the original paid table. -/
def paidInclusion : ↥P ↪ E := ⟨Subtype.val,Subtype.val_injective⟩

theorem paidInclusion_subset (Q : Finset ↥P) : Q.map (paidInclusion P) ⊆ P := by
  intro i hi
  obtain ⟨e,_,rfl⟩ := mem_map.mp hi
  exact e.property

theorem paidInclusion_univ : univ.map (paidInclusion P) = P := by
  refine Subset.antisymm (paidInclusion_subset P _) ?_
  intro i hi
  exact mem_map.mpr ⟨⟨i,hi⟩,mem_univ _,rfl⟩

variable [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]

omit [Fintype F] in
theorem restrictPaid_cut (S : Finset V) :
    (edgeCut (G.restrictPaid P).paid S).map (paidInclusion P) = edgeCut G.paid S ∩ P := by
  ext i
  rw [mem_map,mem_inter]
  constructor
  · rintro ⟨e,he,rfl⟩
    have h := mem_edgeCut.mp he
    exact ⟨mem_edgeCut.mpr h,e.property⟩
  · rintro ⟨hi,hp⟩
    exact ⟨⟨i,hp⟩,by simpa only [mem_edgeCut,restrictPaid] using hi,rfl⟩

/-- Decoding any selection preserves its feasibility in both directions. -/
theorem restrictPaid_feasible (Q : Finset ↥P) :
    (G.restrictPaid P).Feasible Q ↔ G.Feasible (Q.map (paidInclusion P)) := by
  have he (S : Finset V) :
      (edgeCut (G.restrictPaid P).paid S ∩ Q).card =
      (edgeCut G.paid S ∩ Q.map (paidInclusion P)).card := by
    rw [← card_map (paidInclusion P),map_inter,restrictPaid_cut,inter_assoc,
      inter_eq_right.mpr (paidInclusion_subset P Q)]
  simp only [Feasible,he,show (G.restrictPaid P).free = G.free from rfl]

/-- The subnetwork is a valid instance whenever P itself is feasible. -/
theorem restrictPaid_instance (hG : G.IsInstance) (hp : G.Feasible P) :
    (G.restrictPaid P).IsInstance :=
  ⟨hG.1,hG.2.1,(G.restrictPaid_feasible P univ).mpr (by rwa [paidInclusion_univ])⟩

omit [Fintype F] in
theorem restrictPaid_cut_sum {x : E → ℝ} (hn : ∀ i, 0 ≤ x i) (hs : support x ⊆ P)
    (S : Finset V) :
    (∑ e ∈ edgeCut (G.restrictPaid P).paid S, x e.val) = ∑ i ∈ edgeCut G.paid S, x i := by
  calc
    _ = ∑ i ∈ edgeCut G.paid S ∩ P, x i := by
      rw [← restrictPaid_cut G P S,sum_map]
      rfl
    _ = _ := by
      apply sum_subset inter_subset_left
      intro i hi hout
      exact le_antisymm (le_of_not_gt fun h =>
        hout (mem_inter.mpr ⟨hi,hs (mem_support.mpr h)⟩)) (hn i)

omit [DecidableEq E] in
theorem restrictPaid_total {x : E → ℝ} (hn : ∀ i, 0 ≤ x i) (hs : support x ⊆ P) :
    (∑ e : ↥P, x e.val) = ∑ i, x i := by
  rw [← sum_subtype P (fun _ => Iff.rfl) x]
  apply sum_subset (subset_univ _)
  intro i _ hout
  exact le_antisymm (le_of_not_gt fun h => hout (hs (mem_support.mpr h))) (hn i)

theorem restrictPaid_lpFeasible {x : E → ℝ} (hx : G.LPFeasible x) (hs : support x ⊆ P) :
    (G.restrictPaid P).LPFeasible (fun e => x e.val) := by
  refine ⟨fun _ => hx.1 _,fun S hS => ?_⟩
  rw [G.restrictPaid_cut_sum P (fun i => (hx.1 i).1) hs S]
  exact hx.2 S hS

variable [DecidableEq F]

/-- A fixed feasible set P admits a single feasible subset that satisfies
the approximation bound for all boxed vectors supported in P. -/
theorem three_halves_on (hG : G.IsInstance) (hp : G.Feasible P) :
    ∃ Q ⊆ P, G.Feasible Q ∧ ∀ x : E → ℝ, G.LPFeasible x → support x ⊆ P →
      2 * (Q.card : ℝ) ≤ 3 * ∑ e, x e := by
  obtain ⟨Q,hQ,hcost⟩ := (G.restrictPaid P).three_halves (G.restrictPaid_instance P hG hp)
  refine ⟨Q.map (paidInclusion P),paidInclusion_subset P Q,
    (G.restrictPaid_feasible P Q).mp hQ,?_⟩
  intro x hx hs
  have hc := hcost _ (G.restrictPaid_lpFeasible P hx hs)
  rw [restrictPaid_total P (fun i => (hx.1 i).1) hs] at hc
  rwa [card_map]

/-- The box constraints ensure feasibility of the positive support. -/
theorem positive_support (hG : G.IsInstance) {x : E → ℝ} (hx : G.LPFeasible x) :
    ∃ Q ⊆ support x, G.Feasible Q ∧ 2 * (Q.card : ℝ) ≤ 3 * ∑ e, x e := by
  obtain ⟨Q,hsub,hQ,hcost⟩ := G.three_halves_on (support x) hG (G.support_feasible hx)
  exact ⟨Q,hsub,hQ,hcost x hx Subset.rfl⟩

end MAP.Network
