/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CutBasis
import MAP.EvenCuts
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith

/-!
# The rank contributed by a fixed bridge

The fixed edges are the free labels together with a chosen set of
paid labels of value one. If two distinct tight shores avoiding the
root cross the same single fixed label, their symmetric difference
is tight and crosses no fixed edge. On the residual positive columns
its row is the sum of the two rows.
-/

@[expose] public section
noncomputable section
namespace MAP.BridgeRank

open Finset MAP.TightRows Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
  [DecidableEq E] (G : Network V F E) (J : Finset E)

def fixed (S : Finset V) : Finset (F ⊕ E) :=
  (edgeCut G.free S).disjSum (edgeCut G.paid S ∩ J)

def bridges : Finset (F ⊕ E) := by
  classical
  exact univ.filter fun i => ∃ S, fixed G J S = {i}

@[simp] theorem mem_bridges {i : F ⊕ E} :
    i ∈ bridges G J ↔ ∃ S, fixed G J S = {i} := by
  classical
  simp [bridges]

def xorShore (S T : Finset V) := (S \ T) ∪ (T \ S)

private theorem label_xor {I : Type} [Fintype I] (ends : I → Sym2 V)
    (S T : Finset V) (i : I) :
    i ∈ edgeCut ends (xorShore S T) ↔ ¬ (i ∈ edgeCut ends S ↔ i ∈ edgeCut ends T) := by
  obtain ⟨a,b,he⟩ : ∃ a b, ends i = s(a,b) := by
    obtain ⟨a,b⟩ := ends i
    exact ⟨a,b,rfl⟩
  simp only [xorShore,EvenCuts.mem_cut_of_eq he,mem_union,mem_sdiff]
  grind

theorem fixed_xor {S T : Finset V} (he : fixed G J S = fixed G J T) :
    fixed G J (xorShore S T) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hh := iff_of_eq (congrArg (fun A => i ∈ A) he)
  cases i with
  | inl f =>
    simp only [fixed,inl_mem_disjSum,label_xor] at hi hh
    exact hi hh
  | inr e =>
    simp only [fixed,inr_mem_disjSum,mem_inter,label_xor] at hi hh
    exact hi.1 (by simpa [hi.2] using hh)

private theorem label_both {I : Type} [Fintype I] (ends : I → Sym2 V)
    (S T : Finset V) (i : I) (hs : i ∉ edgeCut ends S) (ht : i ∉ edgeCut ends T) :
    i ∉ edgeCut ends (S ∩ T) ∧ i ∉ edgeCut ends (S ∪ T) := by
  obtain ⟨a,b,he⟩ : ∃ a b, ends i = s(a,b) := by
    obtain ⟨a,b⟩ := ends i
    exact ⟨a,b,rfl⟩
  simp only [EvenCuts.mem_cut_of_eq he,mem_inter,mem_union] at *
  grind

theorem fixed_uncross {S T : Finset V} (hs : fixed G J S = ∅)
    (ht : fixed G J T = ∅) :
    fixed G J (S ∩ T) = ∅ ∧ fixed G J (S ∪ T) = ∅ := by
  have hn (i : F ⊕ E) : i ∉ fixed G J (S ∩ T) ∧ i ∉ fixed G J (S ∪ T) := by
    have hh : i ∉ fixed G J S ∧ i ∉ fixed G J T := by simp [hs,ht]
    cases i with
    | inl f =>
      simp only [fixed,inl_mem_disjSum] at hh ⊢
      exact label_both _ _ _ _ hh.1 hh.2
    | inr e =>
      by_cases hj : e ∈ J
      · simp only [fixed,inr_mem_disjSum,mem_inter,and_iff_left hj] at hh ⊢
        exact label_both _ _ _ _ hh.1 hh.2
      · simp [fixed,hj]
  exact ⟨eq_empty_of_forall_notMem (fun i => (hn i).1),eq_empty_of_forall_notMem (fun i => (hn i).2)⟩

def residual (x : E → ℝ) (e : E) := if e ∈ J then 0 else x e

variable {G J} {x : E → ℝ} {S T : Finset V} {r : V} {A : Finset E}

theorem split_capacity (hj : ∀ e ∈ J, x e = 1) (S : Finset V) :
    capacity G x S = ((fixed G J S).card : ℝ) + ∑ e, row G S e * residual J x e := by
  have h (e : E) : x e = (if e ∈ J then 1 else 0) + residual J x e := by
    by_cases h : e ∈ J <;> simp [h,residual]
    exact hj e h
  rw [row_sum,capacity,fixed,card_disjSum,Nat.cast_add,add_assoc]
  congr 1
  calc
    _ = ∑ e ∈ edgeCut G.paid S, ((if e ∈ J then 1 else 0) + residual J x e) :=
      sum_congr rfl fun e _ => h e
    _ = _ := by rw [sum_add_distrib,sum_boole,filter_mem_eq_inter]

omit [Fintype F] in
theorem row_nonnegative (hx : ∀ e, 0 ≤ x e) (S : Finset V) (e : E) :
    0 ≤ row G S e * residual J x e := by
  simp only [row,residual]
  split_ifs <;> simp [hx]

/-- At least two fixed crossings leave no positive residual labels on a tight cut. -/
theorem row_zero (hx : ∀ e, 0 ≤ x e) (hj : ∀ e ∈ J, x e = 1)
    (ht : Tight G x 2 S) (hf : 2 ≤ (fixed G J S).card)
    (hp : ∀ e ∈ A, 0 < residual J x e) :
    row G S ∘ (Subtype.val : ↥A → E) = 0 := by
  have hh := ht.2
  rw [split_capacity hj] at hh
  have hb : (2 : ℝ) ≤ (fixed G J S).card := by exact_mod_cast hf
  funext e
  have hl := single_le_sum (s := univ) (f := fun i => row G S i * residual J x i)
    (fun i _ => row_nonnegative hx _ i) (mem_univ e.val)
  have he := hp _ e.property
  change row G S e.val = 0
  by_contra hn
  have hg := mul_pos (show 0 < row G S e.val by
    unfold row at hn ⊢; split <;> simp_all)
    he
  norm_num at hh
  linarith only [hh,hb,hl,hg]

omit [Fintype F] in
theorem row_xor_bound (G : Network V F E) (S T : Finset V) (e : E) :
    row G (xorShore S T) e ≤ row G S e + row G T e := by
  simp only [row,label_xor]
  by_cases hs : e ∈ edgeCut G.paid S <;> by_cases ht : e ∈ edgeCut G.paid T <;>
    simp [hs,ht]

theorem same_bridge (hx : ∀ e, 0 ≤ x e) (hs : G.CutBounds x) (hj : ∀ e ∈ J, x e = 1)
    (hS : S ∈ oriented G x 2 r) (hT : T ∈ oriented G x 2 r)
    (hn : S ≠ T) (he : fixed G J S = fixed G J T) (ho : (fixed G J S).card = 1)
    (hp : ∀ e ∈ A, 0 < residual J x e) :
    (xorShore S T ∈ oriented G x 2 r ∧ fixed G J (xorShore S T) = ∅) ∧
    row G S ∘ (Subtype.val : ↥A → E) + row G T ∘ (Subtype.val : ↥A → E) =
      row G (xorShore S T) ∘ (Subtype.val : ↥A → E) := by
  obtain ⟨ts,rs⟩ := (mem_oriented G x 2).mp hS
  obtain ⟨tt,rt⟩ := (mem_oriented G x 2).mp hT
  let U := xorShore S T
  have hr : r ∉ U := by simp [U,xorShore,rs,rt]
  have hu : IsNonTrivialCut U := by
    refine ⟨?_,fun h => hr (h.symm ▸ mem_univ r)⟩
    by_contra hh
    apply hn
    ext v
    by_cases hv : v ∈ U
    · exact (hh ⟨_,hv⟩).elim
    simp only [U,xorShore,mem_union,mem_sdiff] at hv
    tauto
  have hfu := fixed_xor G J he
  have hca : capacity G x U ≥ 2 := hs U hu
  have hs' := ts.2
  have ht' := tt.2
  rw [split_capacity hj,ho] at hs'
  rw [split_capacity hj,← he,ho] at ht'
  rw [split_capacity hj,hfu] at hca
  norm_num at hs' ht' hca
  let w := residual J x
  have hmap (e : E) (_ : e ∈ (univ : Finset E)) :
      row G U e * w e ≤ (row G S e + row G T e) * w e :=
    mul_le_mul_of_nonneg_right (row_xor_bound _ _ _ _) (by
      unfold w residual; split; exact le_rfl; exact hx e)
  have hb : (∑ e, (row G S e + row G T e) * w e) ≤ 2 := by
    simp only [w,add_mul,sum_add_distrib]
    linarith only [hs',ht']
  have hu' : Tight G x 2 U := by
    refine ⟨hu,?_⟩
    rw [split_capacity hj,hfu,card_empty,Nat.cast_zero,zero_add,Nat.cast_ofNat]
    exact le_antisymm ((sum_le_sum hmap).trans hb) hca
  refine ⟨⟨(mem_oriented G x 2).mpr ⟨hu',hr⟩,hfu⟩,?_⟩
  funext e
  change row G S e.val + row G T e.val = row G U e.val
  refine (le_antisymm (row_xor_bound _ _ _ _) (le_of_not_gt fun h => ?_)).symm
  have hlt := mul_lt_mul_of_pos_right h (hp _ e.property)
  exact (not_lt_of_ge hca) ((sum_lt_sum hmap ⟨e.val,mem_univ _,hlt⟩).trans_le hb)

end MAP.BridgeRank
