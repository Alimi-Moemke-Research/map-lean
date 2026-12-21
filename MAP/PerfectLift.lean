/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.PerfectSplit
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting both kinds of solutions through a split

Redirect exactly one unit of incident mass to the new endpoint. The
new free edge pays for this potential loss on each cut separating
the two endpoints. For an integral solution we may redirect just one
selected incident label, chosen arbitrarily.
-/

@[expose] public section
namespace MAP.PerfectSplit
open Finset Cslib.Multigraph Cslib.WeightedCut MAP.EvenCuts

variable {V F E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V F E) (v : V) (x d : E → ℝ)

/-- Transfer d from the old realizations to the new ones. -/
noncomputable def lift : Paid G v → ℝ
  | .inl e => x e - d e
  | .inr i => d i.val

omit [DecidableEq E] in
theorem lift_sum (hd0 : ∀ e, e ∉ edgeCut G.paid {v} → d e = 0) :
    (∑ i, lift G v x d i) = ∑ e, x e := by
  rw [Fintype.sum_sum_type]
  simp only [lift,sum_sub_distrib]
  have h : (∑ i : Extra G v, d i.val) = ∑ e, d e :=
    (sum_subtype (edgeCut G.paid {v}) (p := fun e => e ∈ edgeCut G.paid {v})
      (fun _ => Iff.rfl) d).symm.trans
      (sum_subset (subset_univ _) (fun e _ h => hd0 e h))
  rw [h,sub_add_cancel]

theorem merge_lift (hd0 : ∀ e, e ∉ edgeCut G.paid {v} → d e = 0) :
    merge G v (lift G v x d) = x := by
  funext e
  have he : (∑ i : Extra G v, if i.val = e then d i.val else 0) = d e := by
    have hn := sum_subtype (F := inferInstanceAs (Fintype (Extra G v))) (edgeCut G.paid {v}) (p := fun z => z ∈ edgeCut G.paid {v})
      (fun _ => Iff.rfl) (fun z => if z = e then d z else 0)
    rw [← hn,sum_ite_eq']
    split
    · rfl
    · exact (hd0 e ‹_›).symm
  rw [merge,sum_filter,Fintype.sum_sum_type]
  change (∑ z, if z = e then x z - d z else 0) +
    (∑ i : Extra G v, if i.val = e then d i.val else 0) = x e
  rw [he,sum_ite_eq',ite_eq_left (mem_univ _),sub_add_cancel]

variable [Fintype F]

private theorem split_cut (hx : G.LPFeasible x)
    (hd0 : ∀ e, e ∉ edgeCut G.paid {v} → d e = 0)
    (hd : ∀ e, 0 ≤ d e ∧ d e ≤ x e) (hw : ∑ e, d e = 1)
    (S : Finset (Option V)) (hn : none ∈ S) (hv : some v ∉ S) :
    2 ≤ ((edgeCut (split G v).free S).card : ℝ) +
      ∑ i ∈ edgeCut (split G v).paid S, lift G v x d i := by
  rw [free_count,ite_eq_right (fun h => hv (h.mp hn)),Nat.cast_add,Nat.cast_one]
  have hsum : (∑ i ∈ edgeCut (split G v).paid S, lift G v x d i) =
      (∑ e ∈ edgeCut G.paid (restrict S), (x e - d e)) +
      ∑ i : Extra G v, if Sum.inr i ∈ edgeCut (split G v).paid S then d i.val else 0 := by
    have hj : (∑ i ∈ edgeCut (split G v).paid S, lift G v x d i) =
        ∑ i, if i ∈ edgeCut (split G v).paid S then lift G v x d i else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [hj,Fintype.sum_sum_type]
    simp only [lift,old_cut]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [hsum]
  rcases (restrict S).eq_empty_or_nonempty with he | he
  · have hi (i : Extra G v) : Sum.inr i ∈ edgeCut (split G v).paid S := by
      obtain ⟨u,_,_,hu⟩ := extra_ends G v i
      rw [mem_cut_of_eq hu]
      refine .inl ⟨hn,fun hu => ?_⟩
      have hh := mem_restrict.mpr hu
      rw [he] at hh
      exact notMem_empty _ hh
    have hs : (∑ i : Extra G v, d i.val) = ∑ e, d e :=
      (sum_subtype (edgeCut G.paid {v}) (p := fun e => e ∈ edgeCut G.paid {v})
        (fun _ => Iff.rfl) d).symm.trans
        (sum_subset (subset_univ _) (fun e _ h => hd0 e h))
    simp only [hi,ite_true,hs,hw]
    have hpos : 0 ≤ ∑ e ∈ edgeCut G.paid (restrict S), (x e - d e) :=
      sum_nonneg fun e _ => sub_nonneg.mpr (hd e).2
    linarith only [hpos,Nat.cast_nonneg (α := ℝ) (edgeCut G.free (restrict S)).card]
  · have ho : IsNonTrivialCut (restrict S) :=
      ⟨he, fun h => hv (mem_restrict.mp (by rw [h]; exact mem_univ _))⟩
    have hn' : 0 ≤ ∑ i : Extra G v,
        if Sum.inr i ∈ edgeCut (split G v).paid S then d i.val else 0 := by
      refine sum_nonneg fun i _ => ?_
      split
      · exact (hd i.val).1
      · exact le_rfl
    have hbd := sum_le_univ_sum_of_nonneg (s := edgeCut G.paid (restrict S))
      (fun e => (hd e).1)
    rw [sum_sub_distrib]
    linarith only [hx.2 _ ho,hbd,hw,hn']

theorem lift_lp_of_transfer (hx : G.LPFeasible x)
    (hd0 : ∀ e, e ∉ edgeCut G.paid {v} → d e = 0)
    (hd : ∀ e, 0 ≤ d e ∧ d e ≤ x e) (hw : ∑ e, d e = 1) :
    (split G v).LPFeasible (lift G v x d) := by
  constructor
  · rintro (e|i)
    · rw [lift]
      exact ⟨sub_nonneg.mpr (hd e).2, (sub_le_self _ (hd e).1).trans (hx.1 e).2⟩
    · exact ⟨(hd i.val).1, (hd i.val).2.trans (hx.1 i.val).2⟩
  intro S hs
  by_cases h : none ∈ S ↔ some v ∈ S
  · have hh := hx.2 _ (restrict_nontrivial v hs h)
    rw [← restrict_inverse v h,free_expand,← merge_cut,merge_lift G v x d hd0]
    exact hh
  by_cases hn : none ∈ S
  · exact split_cut G v x d hx hd0 hd hw S hn (fun hv => h (iff_of_true hn hv))
  have hv : some v ∈ S := Classical.byContradiction fun hv => h (iff_of_false hn hv)
  have hc := split_cut G v x d hx hd0 hd hw Sᶜ
    (mem_compl.mpr hn) (fun hm => mem_compl.mp hm hv)
  rw [edgeCut_compl,edgeCut_compl] at hc
  exact hc

omit [Fintype E] [DecidableEq E] in
theorem no_free (hv : (incidence G.free v).card = 0) :
    edgeCut G.free {v} = ∅ := by
  refine eq_empty_of_forall_notMem fun f hf => ?_
  obtain ⟨w,hw,u,_,he⟩ := mem_edgeCut.mp hf
  obtain rfl := mem_singleton.mp hw
  have hm : f ∈ incidence G.free w :=
    mem_incidence.mpr ⟨by rw [he]; exact Sym2.mem_iff.mpr (.inl rfl),G.free_loopless _⟩
  rw [card_eq_zero.mp hv] at hm
  exact notMem_empty _ hm

theorem lift_lp (n : 2 ≤ Fintype.card V) (hv : (incidence G.free v).card = 0)
    (hx : G.LPFeasible x) :
    ∃ y : Paid G v → ℝ, (split G v).LPFeasible y ∧ (∑ i, y i) = ∑ e, x e := by
  let L := edgeCut G.paid {v}
  let R := ∑ e ∈ L, x e
  have hlo : 2 ≤ R := by
    have hh := hx.2 _ (isNonTrivialCut_singleton n v)
    rwa [no_free G v hv,card_empty,Nat.cast_zero,zero_add] at hh
  have hpos : 0 < R := by linarith
  let d e := if e ∈ L then x e / R else 0
  have hd0 (e : E) (he : e ∉ L) : d e = 0 := ite_eq_right he
  have hd (e : E) : 0 ≤ d e ∧ d e ≤ x e := by
    unfold d
    split
    · exact ⟨div_nonneg (hx.1 e).1 hpos.le,
        div_le_self (hx.1 e).1 (by linarith only [hlo])⟩
    · exact ⟨le_rfl,(hx.1 e).1⟩
  have hw : ∑ e, d e = 1 := by
    unfold d
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp only [div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hpos.ne'
  exact ⟨_,lift_lp_of_transfer G v x d hx hd0 hd hw,lift_sum G v x d hd0⟩

theorem lift_integral (n : 2 ≤ Fintype.card V) (hv : (incidence G.free v).card = 0)
    (Q : Finset E) (hq : G.Feasible Q) :
    ∃ R : Finset (Paid G v), (split G v).Feasible R ∧ R.card = Q.card := by
  have hqv := hq {v} (isNonTrivialCut_singleton n v)
  rw [no_free G v hv,card_empty,zero_add] at hqv
  obtain ⟨f,hf⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hqv)
  obtain ⟨hfv,hfq⟩ := mem_inter.mp hf
  let x (e : E) : ℝ := if e ∈ Q then 1 else 0
  let d (e : E) : ℝ := if e = f then 1 else 0
  have hx : G.LPFeasible x := by
    constructor
    · intro e
      unfold x
      split <;> simp
    intro S hs
    simp only [x,sum_boole,filter_mem_eq_inter]
    exact_mod_cast hq S hs
  have hd0 (e : E) (he : e ∉ edgeCut G.paid {v}) : d e = 0 :=
    ite_eq_right fun h : e = f => he (h.symm ▸ hfv)
  have hd (e : E) : 0 ≤ d e ∧ d e ≤ x e := by
    by_cases h : e = f
    · simp [x,d,h,hfq]
    · simp only [d,h,ite_false,x]
      split <;> simp
  have hw : ∑ e, d e = 1 := by simp [d]
  have hy := lift_lp_of_transfer G v x d hx hd0 hd hw
  have hs := (split G v).support_feasible hy
  have hi (i : Paid G v) : lift G v x d i = if 0 < lift G v x d i then 1 else 0 := by
    cases i with
    | inl e =>
      by_cases h : e = f
      · simp [lift,x,d,h,hfq]
      · simp only [lift,x,d,h,ite_false,sub_zero]
        split <;> simp
    | inr i =>
      simp only [lift,d]
      split <;> simp
  refine ⟨_,hs,?_⟩
  have hsum := lift_sum G v x d hd0
  have he := sum_congr (s₁ := univ) rfl (fun i _ => hi i)
  rw [sum_boole,hsum] at he
  simp [x] at he
  exact he.symm

end MAP.PerfectSplit
