/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.UniformHalf
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp examples for odd connectivity

Place r mandatory labels and one paid label on each adjacency of a cycle.
For demand 2r+1 the all-halves vector is optimal. Every integral solution
must buy all but at most one paid label, since any two bound an interval.
-/

@[expose] public section
namespace MAP.OddCycle

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {n : ℕ}

def nextV (i : Fin (n+2)) : Fin (n+2) :=
  if h : i.val + 1 < n + 2 then ⟨i.val + 1, h⟩ else 0

def side (i : Fin (n+2)) : Sym2 (Fin (n+2)) := s(i,nextV i)

theorem side_ne (i : Fin (n+2)) : ¬ (side i).IsDiag := by
  rw [side, Sym2.mk_isDiag_iff]
  unfold nextV
  split <;> simp only [Fin.ext_iff, Fin.val_zero] <;> omega

def cycleNet (n r : ℕ) : Network (Fin (n+2)) (Fin (n+2) × Fin r) (Fin (n+2)) where
  free e := side e.1
  paid := side
  free_loopless e := side_ne e.1
  paid_loopless := side_ne

theorem free_count (r : ℕ) (S : Finset (Fin (n+2))) :
    (edgeCut (cycleNet n r).free S).card = (edgeCut side S).card * r := by
  have he : edgeCut (cycleNet n r).free S = edgeCut side S ×ˢ (univ : Finset (Fin r)) := by
    ext e
    simp [mem_edgeCut, cycleNet]
  rw [he,card_product,card_univ,Fintype.card_fin]

private theorem crosses (i : Fin (n+2)) (S : Finset (Fin (n+2))) :
    i ∈ edgeCut side S ↔ ¬ (i ∈ S ↔ nextV i ∈ S) := by
  simp only [mem_edgeCut,side,Sym2.eq_iff,mem_compl]
  constructor
  · rintro ⟨x,hx,y,hy,⟨he,hf⟩ | ⟨he,hf⟩⟩ h
    · exact hy (hf ▸ h.mp (he.symm ▸ hx))
    · exact hy (he ▸ h.mpr (hf.symm ▸ hx))
  · intro hn
    by_cases hi : i ∈ S
    · exact ⟨i,hi,nextV i,fun h => hn (iff_of_true hi h),.inl ⟨rfl,rfl⟩⟩
    exact ⟨nextV i,Classical.byContradiction fun h => hn (iff_of_false hi h),
      i,hi,.inr ⟨rfl,rfl⟩⟩

private theorem two_aux (S : Finset (Fin (n+2))) (hs : S.Nonempty) (hz : 0 ∉ S) :
    2 ≤ (edgeCut side S).card := by
  let a := S.min' hs
  let b := S.max' hs
  have ha : a ∈ S := min'_mem S hs
  have hb : b ∈ S := max'_mem S hs
  have hab : a ≤ b := min'_le S b hb
  have zval : (0 : Fin (n+2)).val = 0 := rfl
  have hap : a ≠ 0 := fun h => hz (h ▸ ha)
  let i : Fin (n+2) := ⟨a.val - 1,by omega⟩
  have hid : i.val = a.val - 1 := rfl
  have hia : nextV i = a := by
    unfold nextV
    split <;> apply Fin.ext <;> simp only [Fin.val_zero] <;> omega
  have hi : i ∉ S := by
    intro h
    have hh : a ≤ i := min'_le S i h
    omega
  have hnb : nextV b ∉ S := by
    unfold nextV
    split
    · intro h
      have hh := le_max' S _ h
      change b.val + 1 ≤ b.val at hh
      omega
    · exact hz
  exact one_lt_card.mpr ⟨i,(crosses i S).mpr fun h => hi (h.mpr (hia ▸ ha)),
    b,(crosses b S).mpr fun h => hnb (h.mp hb),by omega⟩

theorem two_sides (S : Finset (Fin (n+2))) (hs : IsNonTrivialCut S) :
    2 ≤ (edgeCut side S).card := by
  by_cases hz : 0 ∈ S
  · rw [← edgeCut_compl]
    apply two_aux _ _ (by simpa using hz)
    have h := (isNonTrivialCut_iff_card S).mp hs
    rw [← card_pos,card_compl]
    omega
  · exact two_aux S hs.1 hz

/-- Each pair of distinct paid labels is the boundary of a proper interval. -/
theorem interval (i j : Fin (n+2)) (h : i < j) :
    ∃ S : Finset (Fin (n+2)), IsNonTrivialCut S ∧ edgeCut side S = {i,j} := by
  let S := univ.filter (fun v => i < v ∧ v ≤ j)
  have hm (v : Fin (n+2)) : v ∈ S ↔ i < v ∧ v ≤ j := by simp [S]
  have hi : i ∉ S := by simp [hm]
  refine ⟨S,⟨⟨j,(hm j).mpr ⟨h,le_rfl⟩⟩,fun he => hi (he ▸ mem_univ i)⟩,?_⟩
  ext e
  rw [crosses,hm,hm,mem_insert,mem_singleton]
  unfold nextV
  split <;> simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, Fin.val_zero] <;> omega

theorem lp_half (n r : ℕ) : (cycleNet n r).UniformLP (2*r+1) (fun _ => 1/2) := by
  refine ⟨fun _ => by norm_num, fun S hS => ?_⟩
  rw [free_count,sum_const,nsmul_eq_mul]
  change ((2*r+1 : ℕ) : ℝ) ≤ (( (edgeCut side S).card * r : ℕ) : ℝ) +
    ((edgeCut side S).card : ℝ) * (1/2)
  have h := two_sides S hS
  have ha : (2 : ℝ) ≤ (edgeCut side S).card := by exact_mod_cast h
  have hb : ((2*r : ℕ) : ℝ) ≤ (( (edgeCut side S).card * r : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right r h
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [ha,hb]

theorem lp_lower (r : ℕ) (x : Fin (n+2) → ℝ)
    (hx : (cycleNet n r).UniformLP (2*r+1) x) :
    ((n:ℝ)+2)/2 ≤ ∑ e, x e := by
  let G := cycleNet n r
  have hn : 2 ≤ Fintype.card (Fin (n+2)) := by simp
  have h := sum_le_sum (s := univ) (fun v _ => hx.2 {v} (isNonTrivialCut_singleton hn v))
  have hf := Network.sum_singletons G.free G.free_loopless (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at hf
  rw [sum_add_distrib, hf, Network.sum_singletons G.paid G.paid_loopless x] at h
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
  linarith only [h]

theorem necessary (r : ℕ) (Q : Finset (Fin (n+2)))
    (hq : (cycleNet n r).UniformFeasible (2*r+1) Q) : n+1 ≤ Q.card := by
  have small : Qᶜ.card ≤ 1 := by
    refine card_le_one.mpr ?_
    suffices ∀ i ∈ Qᶜ, ∀ j ∈ Qᶜ, i < j → False by
      intro i hi j hj
      exact le_antisymm (le_of_not_gt (this j hj i hi)) (le_of_not_gt (this i hi j hj))
    intro i hi j hj hij
    obtain ⟨S,hs,he⟩ := interval i j hij
    have h := hq S hs
    rw [free_count,he,card_pair hij.ne] at h
    have hi' := mem_compl.mp hi
    have hj' := mem_compl.mp hj
    have h0 : edgeCut (cycleNet n r).paid S ∩ Q = ∅ := by
      change edgeCut side S ∩ Q = ∅
      rw [he]
      ext e
      simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
      rintro ⟨rfl | rfl,hh⟩
      · exact hi' hh
      · exact hj' hh
    rw [h0,card_empty] at h
    omega
  rw [card_compl, Fintype.card_fin] at small
  omega

noncomputable def halfPoint (n : ℕ) (_ : Fin (n+2)) : ℝ := 1/2

theorem exact_optima (n r : ℕ) :
    (cycleNet n r).UniformLP (2*r+1) (halfPoint n) ∧ Half.HalfIntegral (halfPoint n) ∧
    (∑ e, halfPoint n e) = ((n:ℝ)+2)/2 ∧
    (∀ x, (cycleNet n r).UniformLP (2*r+1) x → ((n:ℝ)+2)/2 ≤ ∑ e, x e) ∧
    (∃ Q, (cycleNet n r).UniformFeasible (2*r+1) Q ∧ Q.card = n+1) ∧
    ∀ Q, (cycleNet n r).UniformFeasible (2*r+1) Q → n+1 ≤ Q.card := by
  have hh : Half.HalfIntegral (halfPoint n) := fun _ => .inr (.inl rfl)
  refine ⟨lp_half n r,hh,?_,lp_lower r,?_,necessary r⟩
  · simp only [halfPoint,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  obtain ⟨Q,hq,hc,_⟩ := Half.uniform_support_bound (cycleNet n r) (halfPoint n)
    (lp_half n r) hh
  have ha : Half.halves (halfPoint n) = univ := by ext; simp [halfPoint]
  have hb : Half.ones (halfPoint n) = ∅ := by ext; norm_num [halfPoint]
  rw [ha,hb,card_univ,Fintype.card_fin,card_empty] at hc
  exact ⟨Q,hq,by omega⟩

end MAP.OddCycle

