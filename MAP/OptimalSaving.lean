/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BridgeComponents
public import MAP.SavingBound
public import MAP.TwoForests
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A sharper quadratic saving for matching augmentation

With m blocks and f free pairs, the rank bound gives at most
2m−3+f positive labels at an unboxed basic point. The two-forest
bound ensures that the optimizing slope lies in the permitted interval.
The final statement compares with every optimal boxed vector.
-/

@[expose] public section
noncomputable section
namespace MAP.Saving

open Finset MAP.Sparse MAP.Endpoint MAP.BridgeRank Cslib.Multigraph

variable {V F E : Type} [Fintype F] [Fintype E] [Fintype V]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] (G : Network V F E)

def rankBudget := 2 * m G - 3 + Fintype.card F

omit [DecidableEq F] in
theorem block_support (hm : G.FreeMatching) (r : V) (x : E → ℝ)
    (hn : ∀ e, 0 ≤ x e) (hx : G.CutBounds x)
    (hb : TightRows.HasBasis G x 2 r (BasicPoint.support x)) :
    (BasicPoint.support x).card ≤ rankBudget G := by
  classical
  have hp : Respects G ∅ (G.blockOf hm) := by
    intro S hf u v he hu
    by_cases h : u = v
    · exact h ▸ hu
    obtain ⟨f,hf'⟩ := (G.same_block_iff hm h).mp he
    by_contra hv
    have hc : Sum.inl f ∈ fixed G ∅ S :=
      inl_mem_disjSum.mpr (mem_edgeCut.mpr ⟨u,hu,v,mem_compl.mpr hv,hf'⟩)
    exact notMem_empty _ (hf ▸ hc)
  have hc : bridges G ∅ ⊆ (univ : Finset F).disjSum (∅ : Finset E) := by
    intro i hi
    obtain ⟨S,hs⟩ := (mem_bridges G ∅).mp hi
    have h : i ∈ fixed G ∅ S := hs.symm ▸ mem_singleton_self _
    cases i with
    | inl f => exact inl_mem_disjSum.mpr (mem_univ f)
    | inr e => exact inr_mem_disjSum.mpr (mem_inter.mp (inr_mem_disjSum.mp h)).2
  have hcount := card_le_card hc
  rw [card_disjSum,card_univ,card_empty,add_zero] at hcount
  have ha (e) (h : e ∈ BasicPoint.support x) : 0 < BridgeRank.residual ∅ x e := by simpa [BridgeRank.residual] using h
  have h := rank_bound _ hp hn hx (by simp) ha hb
  rw [G.card_block hm] at h
  unfold rankBudget m
  omega

omit [DecidableEq F] in
theorem sparse_unboxed (hi : G.IsInstance) (r : V) (x : E → ℝ)
    (hn : ∀ e, 0 ≤ x e) (hx : G.CutBounds x) :
    ∃ y : E → ℝ, (∀ e, 0 ≤ y e) ∧ G.CutBounds y ∧
      (∑ e, y e) ≤ (∑ e, x e) ∧ (BasicPoint.support y).card ≤ rankBudget G := by
  obtain ⟨y,hy,hc,hle,hb⟩ := TightRows.exists_basis G 2 r (fun _ => 1) x
    (fun _ => zero_le_one) hn ((TightRows.safe_two G x).mpr hx)
  simp only [one_mul] at hle
  have hs := (TightRows.safe_two G y).mp hc
  exact ⟨y,hy,hs,hle,block_support G hi.2.1 r y hy hs hb⟩

omit [DecidableEq F] in
theorem optimum_excess (hi : G.IsInstance) (x : E → ℝ)
    (ho : ∀ y, G.LPFeasible y → (∑ e, x e) ≤ ∑ e, y e) :
    excess G x ≤ (rankBudget G : ℝ) := by
  obtain ⟨Q,hq,hc⟩ := TwoForests.two_forests G hi
  let y (e : E) := if e ∈ Q then (1 : ℝ) else 0
  have hy : G.LPFeasible y := by
    refine ⟨fun e => ?_,fun S h => ?_⟩
    · unfold y; split <;> simp
    · unfold y
      rw [sum_boole,filter_mem_eq_inter]
      exact_mod_cast hq S h
  have hb := ho y hy
  unfold y at hb
  rw [sum_boole,filter_mem_eq_inter,univ_inter] at hb
  have hcard : Q.card ≤ m G + rankBudget G := by
    have hm := free_card_twice_le G hi.2.1
    unfold rankBudget m
    omega
  have hh : (Q.card : ℝ) ≤ m G + (rankBudget G : ℝ) := by exact_mod_cast hcard
  exact sub_le_iff_le_add'.mpr (hb.trans hh)

theorem sharp_saving (hi : G.IsInstance) (hm : 2 ≤ m G)
    (x : E → ℝ) (h0 : ∀ e, 0 ≤ x e) (hx : G.CutBounds x)
    (hξ : excess G x ≤ (rankBudget G : ℝ)) :
    ∃ Q, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 3 / 2 * (∑ e, x e) - excess G x ^ 2 / (2 * rankBudget G) := by
  obtain ⟨_,hl,_⟩ := mass_bounds hi hx
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by have := hi.1; omega)
  obtain ⟨y,hy0,hy,hyx,hsp⟩ := sparse_unboxed G hi r x h0 hx
  obtain ⟨o⟩ := orientation_exists G hi.2.1
  let A : Finset G.Block := {G.blockOf hi.2.1 r}
  let a := excess G x / (rankBudget G : ℝ)
  have hd : (0 : ℝ) < rankBudget G := by exact_mod_cast
    (show 0 < rankBudget G by unfold rankBudget; omega)
  have ha : a ≤ 1 := (div_le_iff₀ hd).mpr (by simpa using hξ)
  have heq : a * (rankBudget G : ℝ) = excess G x := div_mul_cancel₀ _ hd.ne'
  have hid : excess G x ^ 2 / (2 * rankBudget G) = a * excess G x / 2 := by
    apply (div_eq_iff (by positivity : 2 * (rankBudget G : ℝ) ≠ 0)).mpr
    linarith only [congrArg (fun z : ℝ => z * excess G x) heq]
  obtain ⟨Q,hf,hcost⟩ := recurse a ha _ G hi r o y hy0 hy le_rfl
  have he := remaining_le G A hi.2.1 o (S := ∅) hi.1 hy
  have hm' : Fintype.card G.Block = m G := G.card_block hi.2.1
  rw [hm'] at he hcost
  have he' : remaining G A hi.2.1 o y ∅ ≤ 2 * excess G x := by
    unfold excess
    linarith only [he,hyx]
  have hs : candidates G A hi.2.1 o y ∅ ⊆ BasicPoint.support y :=
    fun d hd => BasicPoint.mem_support.mpr (mem_filter.mp hd).2.1
  have hs' : ((candidates G A hi.2.1 o y ∅).card : ℝ) ≤ rankBudget G :=
    Nat.cast_le.mpr ((card_le_card hs).trans hsp)
  refine ⟨Q,hf,?_⟩
  rw [hid]
  have hslope := congrArg (fun z : ℝ => a * z) heq
  have hdef : excess G x = (∑ e, x e) - m G := rfl
  linarith only [hdef,hslope,hcost,hyx,mul_le_mul_of_nonneg_left he' (sub_nonneg.mpr ha),
    mul_le_mul_of_nonneg_left hs' (sq_nonneg a)]

/-- Equation (8) in Appendix F. -/
theorem optimal_quadratic (hi : G.IsInstance) (hm : 2 ≤ m G)
    (x : E → ℝ) (hx : G.LPFeasible x)
    (ho : ∀ y, G.LPFeasible y → (∑ e, x e) ≤ ∑ e, y e) :
    ∃ Q, G.Feasible Q ∧
      (Q.card : ℝ) ≤ 3 / 2 * (∑ e, x e) - excess G x ^ 2 / (2 * rankBudget G) :=
  sharp_saving G hi hm x (fun e => (hx.1 e).1) hx.2 (optimum_excess G hi x ho)

end MAP.Saving
