/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentGraphMatching
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Comparing attained optima in the expanded family

Taking a minimum over purchases and an LP minimizer on the compact
feasible set gives the precise comparison with the ratio of the original
expanded caterpillar at the same k.
-/

@[expose] public section
namespace MAP.Attachment.Graph

open Expanded Finset Cslib.Multigraph Cslib.WeightedCut

section
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E)

omit [DecidableEq E] in
theorem lp_compact : IsCompact {y : E → ℝ | G.LPFeasible y} := by
  have he : {y : E → ℝ | G.LPFeasible y} =
      Set.Icc (0 : E → ℝ) 1 ∩ {y : E → ℝ | G.CutBounds y} := by
    ext y
    change ((∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧ G.CutBounds y) ↔
      ((∀ e, 0 ≤ y e) ∧ (∀ e, y e ≤ 1)) ∧ G.CutBounds y
    rw [forall_and]
  rw [he]
  apply isCompact_Icc.inter_right
  unfold Network.CutBounds
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun S => isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const (continuous_const.add
    (continuous_finsetSum _ (fun i _ => continuous_apply i)))

theorem lp_min (hf : G.Feasible univ) :
    ∃ x, G.LPFeasible x ∧ ∀ y, G.LPFeasible y → (∑ e, x e) ≤ ∑ e, y e := by
  have h : G.LPFeasible (fun _ => 1) := by
    refine ⟨by simp,?_⟩
    intro S hS
    have hc := hf S hS
    rw [inter_univ] at hc
    simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc
  have hc : Continuous (fun x : E → ℝ => ∑ e, x e) :=
    continuous_finsetSum _ fun i _ => continuous_apply i
  obtain ⟨x,hx,ho⟩ := (lp_compact G).exists_isMinOn ⟨_,h⟩ hc.continuousOn
  exact ⟨x,hx,fun _ hy => ho hy⟩

theorem integral_min (hf : G.Feasible univ) :
    ∃ P, G.Feasible P ∧ ∀ Q, G.Feasible Q → P.card ≤ Q.card := by
  classical
  let L : Finset (Finset E) := univ.filter G.Feasible
  have hl (Q : Finset E) : Q ∈ L ↔ G.Feasible Q := by simp [L]
  obtain ⟨P,hP,h⟩ := exists_min_image L Finset.card ⟨_,(hl _).mpr hf⟩
  exact ⟨P,(hl _).mp hP,fun Q hQ => h Q ((hl _).mpr hQ)⟩
end

variable {k : ℕ}

theorem optima (hk : 2 ≤ k) (s : ℕ → Choice) :
    ∃ P x, (network k s).Feasible P ∧ (network k s).LPFeasible x ∧
      (∀ Q, (network k s).Feasible Q → P.card ≤ Q.card) ∧
      (∀ y, (network k s).LPFeasible y → (∑ e, x e) ≤ ∑ e, y e) ∧
      0 < (∑ e, x e) ∧ (P.card : ℝ) / (∑ e, x e) ≤ MAP.Lower.ratio k ∧
      ((H k s ∪ W k s).Nonempty → (P.card : ℝ) / (∑ e, x e) < MAP.Lower.ratio k) := by
  have hf := (instance_ok hk s).2.2
  obtain ⟨P,hP,hmin⟩ := integral_min _ hf
  obtain ⟨x,hx,hopt⟩ := lp_min _ hf
  obtain ⟨Q,hQ,_,h⟩ := full hk s
  obtain ⟨hp,hle,hlt⟩ := h x hx
  have hc := div_le_div_of_nonneg_right (Nat.cast_le.mpr (hmin Q hQ)) hp.le
  exact ⟨P,x,hP,hx,hmin,hopt,hp,hc.trans hle,fun hn => hc.trans_lt (hlt hn)⟩

end MAP.Attachment.Graph
