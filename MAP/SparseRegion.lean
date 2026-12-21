/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseCore
import MAP.ForestPaths
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Regions between nested designated cuts

A regular vertex has zero or two incident medium links. Between two
nested cuts with disjoint boundaries there are six outgoing medium
links. With at most two blocks, either three vertices supply those
ends or a fourth vertex forces an internal medium link. Both cases
consume at least t of total degree excess.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Cslib.Multigraph MAP.EvenCuts

variable {V F E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V F E} {x : E → ℝ} {t : ℝ} {A : Finset E} {S T R : Finset V}

private def inside (G : Network V F E) (C : Finset E) (R : Finset V) :=
  links G.paid R R ∩ C

/-- Count a medium label once on the boundary and twice in the interior.
The identity applies to both cardinalities and LP weights. -/
private theorem ends_sum {M : Type} [AddCommMonoid M] (G : Network V F E)
    (C : Finset E) (R : Finset V) (w : E → M) :
    (∑ v ∈ R, ∑ e ∈ incidence G.paid v ∩ C, w e) =
      (∑ e ∈ edgeCut G.paid R ∩ C, w e) +
      (∑ e ∈ inside G C R, w e) + (∑ e ∈ inside G C R, w e) := by
  have as_sum (U : Finset E) :
      ∑ e ∈ U ∩ C, w e = ∑ e ∈ C, if e ∈ U then w e else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_comm]
  unfold inside
  simp_rw [as_sum]
  rw [sum_comm,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨a,b,he⟩ : ∃ a b, G.paid e = s(a,b) := by
    obtain ⟨a,b⟩ := G.paid e
    exact ⟨a,b,rfl⟩
  have hne : a ≠ b := by simpa [he,Sym2.mk_isDiag_iff] using G.paid_loopless e
  have count_ends (v : V) :
      (if e ∈ incidence G.paid v then w e else 0) =
        (if a = v then w e else 0) + (if b = v then w e else 0) := by
    simp only [mem_incidence_of_ends_eq he,and_iff_left hne]
    by_cases ha : a = v
    · subst v
      simp [hne.symm]
    · simp [ha,Ne.symm ha,eq_comm]
  simp only [count_ends,sum_add_distrib,sum_ite_eq,mem_cut_of_eq he,mem_links_of_eq he]
  by_cases ha : a ∈ R <;> by_cases hb : b ∈ R <;> simp [ha,hb]

private theorem cut_difference {I : Type} [Fintype I] (p : I → Sym2 V)
    (hts : T ⊆ S) (e : I) :
    e ∈ edgeCut p (S \ T) ↔
      (e ∈ edgeCut p S ∧ e ∉ edgeCut p T) ∨ (e ∈ edgeCut p T ∧ e ∉ edgeCut p S) := by
  obtain ⟨a,b,he⟩ : ∃ a b, p e = s(a,b) := by
    obtain ⟨a,b⟩ := p e
    exact ⟨a,b,rfl⟩
  have ha : a ∈ T → a ∈ S := @hts a
  have hb : b ∈ T → b ∈ S := @hts b
  simp only [mem_cut_of_eq he,mem_sdiff]
  tauto

private theorem boundary_difference (hts : T ⊆ S)
    (hd : Disjoint (boundary G x t S) (boundary G x t T)) :
    boundary G x t (S \ T) = boundary G x t S ∪ boundary G x t T := by
  ext e
  have hn : e ∈ boundary G x t S → e ∉ boundary G x t T := fun hm => disjoint_left.mp hd hm
  simp only [boundary,mem_union,mem_inter,cut_difference G.paid hts e] at hn ⊢
  tauto

variable [Fintype F]

omit [Fintype V] in
private theorem regular_degree {v : V} (hr : Regular G x t v) :
    count G (medium x t) v = 0 ∨
      count G (medium x t) v = 2 ∧ (incidence G.free v).card = 1 := by
  rcases hr.2 with ⟨hm,⟨hc,_⟩ | ⟨hc,_⟩⟩ | ⟨_,hc,_⟩
  · exact .inr ⟨hc,hm⟩
  · exact .inl hc
  · exact .inl hc

private def sources (G : Network V F E) (x : E → ℝ) (t : ℝ) (R : Finset V) :=
  R.filter fun v => count G (medium x t) v = 2

private theorem regular_count (hr : ∀ v ∈ R, Regular G x t v) :
    2 * (sources G x t R).card =
      (boundary G x t R).card + 2 * (inside G (medium x t) R).card := by
  have hsum : (∑ v ∈ R, count G (medium x t) v) =
      ∑ v ∈ R, if count G (medium x t) v = 2 then 2 else 0 := by
    refine sum_congr rfl fun v hv => ?_
    rcases regular_degree (hr _ hv) with h | h <;> simp [*]
  have hs := ends_sum G (medium x t) R (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at hs
  rw [← sum_filter,sum_const,smul_eq_mul] at hsum
  unfold count at hsum
  unfold boundary sources count
  omega

/-- A shore of odd medium boundary size contains an irregular vertex. -/
theorem Designated.has_irregular (hS : Designated G x t A S) :
    (S ∩ irregular G x t).Nonempty := by
  by_contra hn
  have hr (v : V) (hv : v ∈ S) : Regular G x t v := by
    by_contra h
    exact hn ⟨v,mem_inter.mpr ⟨hv,(mem_irregular G x t).mpr h⟩⟩
  have := regular_count hr
  have := hS.2.2.1
  omega

private theorem free_empty (hS : Designated G x t A S) : edgeCut G.free S = ∅ :=
  card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hS.2.1)

private theorem paid_lower (hS : Designated G x t A S) (hx : G.LPFeasible x) :
    2 - t / 2 ≤ ∑ e ∈ boundary G x t S, x e := by
  have hn : edgeCut G.paid S ∩ (large x t ∪ A) = ∅ :=
    card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hS.2.1)
  have hc : (∑ e ∈ edgeCut G.paid S, x e) ≤
      (∑ e ∈ boundary G x t S, x e) + mass G x t S := by
    unfold boundary mass
    rw [← filter_mem_eq_inter,← filter_mem_eq_inter,sum_filter,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    have hl : x e < 1 - t := by
      by_contra! h
      have hh := mem_inter.mpr ⟨he,mem_union_left A
        (show e ∈ large x t from mem_filter.mpr ⟨mem_univ _,h⟩)⟩
      rw [hn] at hh
      exact notMem_empty _ hh
    by_cases hz : 0 < x e
    · by_cases ht : t ≤ x e
      · have hm : e ∈ medium x t := mem_filter.mpr ⟨mem_univ _,ht,hl⟩
        rw [ite_eq_left hm]
        split <;> linarith
      · have hs : e ∈ small x t := mem_filter.mpr ⟨mem_univ _,hz,lt_of_not_ge ht⟩
        rw [ite_eq_left hs]
        split <;> linarith
    · simp [le_antisymm (le_of_not_gt hz) (hx.1 e).1]
  have hlp := hx.2 S hS.1
  rw [free_empty hS,card_empty,Nat.cast_zero] at hlp
  linarith only [hlp,hc,hS.2.2.2]

private theorem paid_upper (hi : G.IsInstance) (hx : G.LPFeasible x)
    (hr : ∀ v ∈ R, Regular G x t v) :
    (∑ e ∈ boundary G x t R, x e) + (∑ e ∈ inside G (medium x t) R, x e) +
      (∑ e ∈ inside G (medium x t) R, x e) ≤
      (sources G x t R).card + ∑ v ∈ R, G.excess x v := by
  have hb (v : V) (hv : v ∈ R) :
      ∑ e ∈ incidence G.paid v ∩ medium x t, x e ≤
        (if count G (medium x t) v = 2 then 1 else 0 : ℝ) + G.excess x v := by
    rcases regular_degree (hr _ hv) with he | ⟨he,hf⟩
    · rw [ite_eq_right (by omega),zero_add]
      rw [card_eq_zero.mp he,sum_empty]
      exact G.excess_nonneg hi.1 hx.2 v
    · rw [ite_eq_left he,Network.excess,Forest.singleton_cut _ G.free_loopless,
        Forest.singleton_cut _ G.paid_loopless,hf,Nat.cast_one]
      have h : ∑ e ∈ incidence G.paid v ∩ medium x t, x e ≤ ∑ e ∈ incidence G.paid v, x e :=
        sum_le_sum_of_subset_of_nonneg inter_subset_left (fun e _ _ => (hx.1 e).1)
      linarith only [h]
  have hs := sum_le_sum hb
  rw [ends_sum,sum_add_distrib,sum_boole] at hs
  exact hs

private theorem few_sources (hi : G.IsInstance) (x : E → ℝ) (t : ℝ)
    (hfree : edgeCut G.free R = ∅)
    (hbudget : (∑ v ∈ R, (2 - (incidence G.free v).card)) < 6) :
    (sources G x t R).card ≤ 4 := by
  have hdeg := Forest.degree_sum G R
  rw [hfree,card_empty] at hdeg
  have hub : ∑ v ∈ R, Forest.degree G v ≤ ∑ _v ∈ R, 1 := sum_le_sum fun v _ => hi.2.1 v
  have he : (∑ v ∈ R, (2 - (incidence G.free v).card)) + (∑ v ∈ R, Forest.degree G v) =
      ∑ _v ∈ R, 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => Nat.sub_add_cancel ((hi.2.1 v).trans (by decide))
  rw [sum_const,smul_eq_mul] at he
  rw [sum_const,smul_eq_mul] at hub
  exact (card_le_card (show sources G x t R ⊆ R from filter_subset _ _)).trans (by omega)

/-- A region between successive disjoint boundaries either contains
an irregular vertex, accounts for at least three whole blocks, or
has at least t of total degree excess. -/
theorem Designated.region (hS : Designated G x t A S) (hT : Designated G x t A T)
    (hi : G.IsInstance) (hx : G.LPFeasible x) (ht : 0 < t) (ht' : t ≤ 1 / 4)
    (hsub : T ⊂ S) (hd : Disjoint (boundary G x t S) (boundary G x t T)) :
    ((S \ T) ∩ irregular G x t).Nonempty ∨
      6 ≤ (∑ v ∈ S \ T, (2 - (incidence G.free v).card)) ∨
      t ≤ ∑ v ∈ S \ T, G.excess x v := by
  let R := S \ T
  by_cases hn : (R ∩ irregular G x t).Nonempty
  · exact .inl hn
  right
  by_cases hb : 6 ≤ ∑ v ∈ R, (2 - (incidence G.free v).card)
  · exact .inl hb
  right
  have hr (v : V) (hv : v ∈ R) : Regular G x t v := by
    by_contra h
    exact hn ⟨v,mem_inter.mpr ⟨hv,(mem_irregular G x t).mpr h⟩⟩
  have hfree : edgeCut G.free R = ∅ := by
    ext f
    simp only [R,cut_difference G.free hsub.1,free_empty hS,free_empty hT,notMem_empty]
    tauto
  have hs := few_sources hi x t hfree (lt_of_not_ge hb)
  have he : boundary G x t R = boundary G x t S ∪ boundary G x t T :=
    boundary_difference hsub.1 hd
  have ho : 4 - t ≤ ∑ e ∈ boundary G x t R, x e := by
    rw [he,sum_union hd]
    linarith only [paid_lower hS hx,paid_lower hT hx]
  have hu := paid_upper hi hx hr
  by_cases h3 : (sources G x t R).card ≤ 3
  · have hc : ((sources G x t R).card : ℝ) ≤ 3 := by exact_mod_cast h3
    have hz : 0 ≤ ∑ e ∈ inside G (medium x t) R, x e :=
      sum_nonneg fun _ he => ht.le.trans (mem_filter.mp (mem_inter.mp he).2).2.1
    change t ≤ ∑ v ∈ R, G.excess x v
    linarith only [hc,hz,ho,hu,ht']
  · have hc : ((sources G x t R).card : ℝ) ≤ 4 := by exact_mod_cast hs
    have hm := regular_count hr
    rw [he,card_union_of_disjoint hd,hS.2.2.1,hT.2.2.1] at hm
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (inside G (medium x t) R).card by omega)
    have hmed : t ≤ x e := (mem_filter.mp (mem_inter.mp he).2).2.1
    have hz : t ≤ ∑ e ∈ inside G (medium x t) R, x e :=
      hmed.trans (single_le_sum (fun e _ => (hx.1 e).1) he)
    change t ≤ ∑ v ∈ R, G.excess x v
    linarith only [hc,hz,ho,hu]

end MAP.Sparse
