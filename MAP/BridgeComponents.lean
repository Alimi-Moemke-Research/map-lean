/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BridgeRank
public import MAP.Half
public import MAP.Blocks
import MAP.EvenCuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Components and bridges in the rank bound

Two vertices lie in the same fixed component precisely when every
cut avoiding fixed edges keeps them on the same side. Use the list
of such shores containing a vertex as its component identifier.
-/

@[expose] public section
noncomputable section
namespace MAP.BridgeRank

open Finset MAP.TightRows Cslib.Multigraph Cslib.WeightedCut MAP.BasicPoint

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
  [DecidableEq E] (G : Network V F E) (J : Finset E)

def signature (v : V) : Finset (Finset V) := by
  classical
  exact univ.filter (fun S => fixed G J S = ∅ ∧ v ∈ S)

theorem mem_signature (v : V) (S : Finset V) :
    S ∈ signature G J v ↔ fixed G J S = ∅ ∧ v ∈ S := by
  classical
  simp [signature]

def components : Finset (Finset (Finset V)) := univ.image (signature G J)
def part (v : V) : ↥(components G J) := ⟨_,mem_image_of_mem (signature G J) (mem_univ v)⟩

theorem part_onto : Function.Surjective (part G J) := by
  intro c
  obtain ⟨v,_,he⟩ := mem_image.mp c.property
  exact ⟨v,Subtype.ext he⟩

theorem part_respects : Respects G J (part G J) := by
  intro S hs u v h hu
  have he : signature G J u = signature G J v := congrArg Subtype.val h
  exact ((mem_signature G J v S).mp (he ▸ (mem_signature G J u S).mpr ⟨hs,hu⟩)).2

theorem part_eq {u v : V} (h : ∀ S, fixed G J S = ∅ → u ∈ S → v ∈ S)
    (h' : ∀ S, fixed G J S = ∅ → v ∈ S → u ∈ S) :
    part G J u = part G J v := by
  apply Subtype.ext
  change signature G J u = signature G J v
  ext S
  rw [mem_signature,mem_signature]
  exact ⟨fun a => ⟨a.1,h _ a.1 a.2⟩,fun a => ⟨a.1,h' _ a.1 a.2⟩⟩

def shore (c : ↥(components G J)) := univ.filter (fun v => part G J v = c)

@[simp] theorem in_shore (v : V) (c : ↥(components G J)) :
    v ∈ shore G J c ↔ part G J v = c := by simp [shore]

theorem fixed_shore (c : ↥(components G J)) : fixed G J (shore G J c) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨u,hu,v,hv,h⟩ : ∃ u ∈ shore G J c, ∃ v ∉ shore G J c,
      ∀ S, ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) → i ∈ fixed G J S := by
    cases i with
    | inl f =>
      obtain ⟨u,hu,v,hv,he⟩ := mem_edgeCut.mp (inl_mem_disjSum.mp hi)
      exact ⟨u,hu,v,mem_compl.mp hv,fun S h => inl_mem_disjSum.mpr
        ((EvenCuts.mem_cut_of_eq he).mpr h)⟩
    | inr e =>
      obtain ⟨hc,hj⟩ := mem_inter.mp (inr_mem_disjSum.mp hi)
      obtain ⟨u,hu,v,hv,he⟩ := mem_edgeCut.mp hc
      exact ⟨u,hu,v,mem_compl.mp hv,fun S h => inr_mem_disjSum.mpr
        (mem_inter.mpr ⟨(EvenCuts.mem_cut_of_eq he).mpr h,hj⟩)⟩
  have he : part G J u = part G J v := by
    apply part_eq
    · intro S hs ha
      by_contra hb
      exact notMem_empty i (hs ▸ h S (.inl ⟨ha,hb⟩))
    · intro S hs ha
      by_contra hb
      exact notMem_empty i (hs ▸ h S (.inr ⟨ha,hb⟩))
  exact hv ((in_shore _ _ _ _).mpr (he.symm.trans ((in_shore _ _ _ _).mp hu)))

theorem shore_nontrivial (h : 2 ≤ (components G J).card) (c : ↥(components G J)) :
    IsNonTrivialCut (shore G J c) := by
  obtain ⟨u,hu⟩ := part_onto G J c
  refine ⟨⟨u,(in_shore _ _ _ _).mpr hu⟩,?_⟩
  obtain ⟨a,ha,he⟩ := exists_mem_ne h c.val
  obtain ⟨v,hv⟩ := part_onto G J ⟨a,ha⟩
  intro hS
  have hv' := (in_shore G J v c).mp (hS.symm ▸ mem_univ v)
  exact he (congrArg Subtype.val (hv.symm.trans hv'))

theorem sum_shore_le (e : E) :
    (∑ c : ↥(components G J), row G (shore G J c) e) ≤ 2 := by
  obtain ⟨u,v,he⟩ : ∃ u v, G.paid e = s(u,v) := by
    obtain ⟨u,v⟩ := G.paid e
    exact ⟨u,v,rfl⟩
  have he' (c : ↥(components G J)) : row G (shore G J c) e ≤
      (if part G J u = c then (1 : ℝ) else 0) + (if part G J v = c then 1 else 0) := by
    simp only [row,EvenCuts.mem_cut_of_eq he,in_shore]
    by_cases h : part G J u = c <;> by_cases k : part G J v = c <;> simp [h,k]
  refine (sum_le_sum (s := univ) (fun c _ => he' c)).trans ?_
  rw [sum_add_distrib,sum_ite_eq,sum_ite_eq]
  norm_num

theorem component_cost (x : E → ℝ) (hx : G.LPFeasible x)
    (he : J = Half.ones x) (hk : 2 ≤ (components G J).card) :
    ((components G J).card : ℝ) ≤ ∑ e ∈ fractional x, x e := by
  have hj : ∀ e ∈ J, x e = 1 := fun e h => (Half.mem_ones x).mp (he ▸ h)
  have hc (c : ↥(components G J)) :
      (2 : ℝ) ≤ ∑ e, row G (shore G J c) e * residual J x e := by
    have hc : (2 : ℝ) ≤ capacity G x (shore G J c) := hx.2 _ (shore_nontrivial G J hk c)
    rw [split_capacity hj,fixed_shore,card_empty,Nat.cast_zero,zero_add] at hc
    exact hc
  have hs := sum_le_sum (s := univ) (fun c _ => hc c)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,sum_comm] at hs
  have ht : (∑ e, ∑ c : ↥(components G J), row G (shore G J c) e * residual J x e) ≤
      2 * ∑ e ∈ fractional x, x e := by
    rw [← univ_inter (fractional x),← sum_ite_mem,mul_sum]
    refine sum_le_sum fun e _ => ?_
    rw [← sum_mul]
    by_cases h : e ∈ J
    · have h1 := hj _ h
      simp [residual,h,h1]
    have hlt : x e < 1 := lt_of_le_of_ne (hx.1 e).2
      (fun he' => h (he.symm ▸ (Half.mem_ones x).mpr he'))
    by_cases hp : 0 < x e
    · rw [ite_eq_left (mem_fractional.mpr ⟨hp,hlt⟩),residual,ite_eq_right h]
      exact mul_le_mul_of_nonneg_right (sum_shore_le G J e) hp.le
    have hz := le_antisymm (not_lt.mp hp) (hx.1 e).1
    simp [residual,h,hz]
  linarith only [hs,ht]

theorem boxed_components (x : E → ℝ) (r : V) (hx : G.LPFeasible x)
    (hb : HasBasis G x 2 r (fractional x)) :
    (fractional x).card ≤ (bridges G (Half.ones x)).card + (2*(components G (Half.ones x)).card-3) := by
  have hp (e) (h : e ∈ fractional x) : 0 < residual (Half.ones x) x e := by
    obtain ⟨h0,h1⟩ := mem_fractional.mp h
    simpa [residual,h1.ne] using h0
  have h := rank_bound _ (part_respects G (Half.ones x)) (fun e => (hx.1 e).1)
    hx.2 (fun _ h => (Half.mem_ones x).mp h) hp hb
  rwa [Fintype.card_coe] at h

theorem boxed_rank (x : E → ℝ) (r : V) (hf : IsEmpty F) (hx : G.LPFeasible x)
    (hb : HasBasis G x 2 r (fractional x)) :
    ∃ k : ℕ, (fractional x).card ≤ (Half.ones x).card + (2*k-3) ∧
      (2 ≤ k → (k : ℝ) ≤ ∑ e ∈ fractional x, x e) := by
  let B := Half.ones x
  have hsub : bridges G B ⊆ (∅ : Finset F).disjSum B := by
    intro i hi
    obtain ⟨S,hs⟩ := (mem_bridges G B).mp hi
    have h : i ∈ fixed G B S := hs.symm ▸ mem_singleton_self _
    cases i with
    | inl f => exact (hf.false f).elim
    | inr e => exact inr_mem_disjSum.mpr (mem_inter.mp (inr_mem_disjSum.mp h)).2
  have h := card_le_card hsub
  rw [card_disjSum,card_empty,zero_add] at h
  exact ⟨(components G B).card,(boxed_components G x r hx hb).trans (Nat.add_le_add_right h _),
    component_cost G B x hx rfl⟩

theorem unboxed_components (x : E → ℝ) (r : V) (hn : ∀ e, 0 ≤ x e)
    (hx : G.CutBounds x) (hb : HasBasis G x 2 r (support x)) :
    (support x).card ≤ (bridges G ∅).card + (2*(components G ∅).card-3) := by
  have hp (e) (h : e ∈ support x) : 0 < residual ∅ x e := by simpa [residual] using h
  have h := rank_bound _ (part_respects G ∅) hn hx (by simp) hp hb
  rwa [Fintype.card_coe] at h

end MAP.BridgeRank
