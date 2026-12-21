/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.UniformHalf
public import MAP.Prism
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharpness for every positive even uniform demand

Start with the three mandatory rungs and the two paid triangles of the
prism. Each extra mandatory spanning cycle raises the uniform demand
by two while keeping the paid optimum at three fractionally and four
integrally.
-/

@[expose] public section
namespace MAP.EvenPrism

open Finset Cslib.Multigraph Cslib.WeightedCut
open Prism (Vertex Paid halfPoint integralSet)

def nextV (v : Vertex) : Vertex :=
  if v.1 then (false, v.2 + 1) else (true, v.2)

def cycle (v : Vertex) : Sym2 Vertex := s(v,nextV v)

private def boundary (S : Finset Vertex) : Finset Vertex :=
  univ.filter (fun v => ¬ (v ∈ S ↔ nextV v ∈ S))

private theorem cycle_cut (S : Finset Vertex) :
    edgeCut cycle S = boundary S := by
  ext v
  simp only [mem_edgeCut,cycle,Sym2.eq_iff,mem_compl,boundary,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,y,hy,⟨he,hf⟩ | ⟨he,hf⟩⟩ h
    · exact hy (hf ▸ h.mp (he ▸ hx))
    · exact hy (he ▸ h.mpr (hf ▸ hx))
  · intro hn
    by_cases ha : v ∈ S
    · exact ⟨v,ha,nextV v,fun hb => hn (iff_of_true ha hb),.inl ⟨rfl,rfl⟩⟩
    · exact ⟨nextV v,Classical.byContradiction fun hb => hn (iff_of_false ha hb),v,ha,
        .inr ⟨rfl,rfl⟩⟩

private theorem cycle_lower (S : Finset Vertex) (hs : IsNonTrivialCut S) :
    2 ≤ (edgeCut cycle S).card := by
  rw [cycle_cut]
  rw [isNonTrivialCut_iff_card, Prism.card_vertex] at hs
  have check : ∀ T : Finset Vertex, 0 < T.card ∧ T.card < 6 → 2 ≤ (boundary T).card := by
    decide
  exact check S hs

private theorem cycle_singleton (v : Vertex) : (edgeCut cycle {v}).card = 2 := by
  rw [cycle_cut]
  have check : ∀ u : Vertex, (boundary {u}).card = 2 := by decide
  exact check v

abbrev Free (r : ℕ) := Fin 3 ⊕ Fin r × Vertex

def network (r : ℕ) : Network Vertex (Free r) Paid where
  free := Sum.elim Prism.network.free (fun p => cycle p.2)
  paid := Prism.network.paid
  free_loopless := by
    rintro (f | ⟨_,v⟩)
    · exact Prism.network.free_loopless f
    · have h : ∀ w : Vertex, w ≠ nextV w := by decide
      exact fun he => h v (Sym2.mk_isDiag_iff.mp he)
  paid_loopless := Prism.network.paid_loopless

private theorem free_cut (r : ℕ) (S : Finset Vertex) :
    (edgeCut (network r).free S).card =
      (edgeCut Prism.network.free S).card + r * (edgeCut cycle S).card := by
  have he : edgeCut (network r).free S =
      (edgeCut Prism.network.free S).disjSum (univ ×ˢ edgeCut cycle S) := by
    ext f
    cases f with
    | inl i => rw [inl_mem_disjSum]; simp only [mem_edgeCut,network,Sum.elim_inl]
    | inr i => rw [inr_mem_disjSum]; simp only [mem_product,mem_univ,true_and,
        mem_edgeCut,network,Sum.elim_inr]
  rw [he,card_disjSum,card_product,card_univ,Fintype.card_fin]

private theorem free_lower (r : ℕ) (S : Finset Vertex) (hs : IsNonTrivialCut S) :
    (edgeCut Prism.network.free S).card + 2 * r ≤ (edgeCut (network r).free S).card := by
  rw [free_cut, mul_comm 2]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left r (cycle_lower S hs)) _

private theorem free_singleton (r : ℕ) (v : Vertex) :
    (edgeCut (network r).free {v}).card = 2 * r + 1 := by
  have h : ∀ u : Vertex, (edgeCut Prism.network.free {u}).card = 1 := by decide
  rw [free_cut, cycle_singleton, h]
  omega

theorem halfPoint_feasible (r : ℕ) : (network r).UniformLP (2 * r + 2) halfPoint := by
  refine ⟨Prism.halfPoint_feasible.1,fun S hs => ?_⟩
  have hc : ((edgeCut Prism.network.free S).card : ℝ) + 2 * r ≤
      (edgeCut (network r).free S).card := by exact_mod_cast free_lower r S hs
  change _ ≤ _ + ∑ e ∈ edgeCut Prism.network.paid S, halfPoint e
  push_cast
  linarith only [hc,Prism.halfPoint_feasible.2 S hs]

theorem integralSet_feasible (r : ℕ) : (network r).UniformFeasible (2 * r + 2) integralSet := by
  intro S hs
  change _ ≤ _ + (edgeCut Prism.network.paid S ∩ integralSet).card
  have := free_lower r S hs
  have := Prism.integralSet_feasible S hs
  omega

theorem halfPoint_optimal (r : ℕ) {x : Paid → ℝ}
    (hx : (network r).UniformLP (2 * r + 2) x) : 3 ≤ ∑ e, x e := by
  have hv (v : Vertex) : 1 ≤ ∑ e ∈ edgeCut Prism.network.paid {v}, x e := by
    have hc := hx.2 _ (isNonTrivialCut_singleton Prism.instance_ok.1 v)
    rw [free_singleton] at hc
    change _ ≤ _ + ∑ e ∈ edgeCut Prism.network.paid {v}, x e at hc
    push_cast at hc
    linarith only [hc]
  have hsum := sum_le_sum (s := univ) (fun v _ => hv v)
  rw [Network.sum_singletons Prism.network.paid Prism.network.paid_loopless x,
    sum_const,card_univ,Prism.card_vertex] at hsum
  norm_num at hsum
  linarith only [hsum]

private theorem paid_singleton (v : Vertex) :
    edgeCut Prism.network.paid {v} = univ.filter (fun e => e.1 = v.1 ∧ e.2 ≠ v.2) := by
  revert v
  decide

private def row (P : Finset Paid) (b : Bool) : Finset Paid :=
  P.filter (fun e => e.1 = b)

private theorem triangle_bound (r : ℕ) {P : Finset Paid}
    (hp : (network r).UniformFeasible (2 * r + 2) P) (b : Bool) :
    2 ≤ (row P b).card := by
  by_contra hn
  obtain ⟨⟨c,i⟩,hsub⟩ := card_le_one_iff_subset_singleton.mp
    (show (row P b).card ≤ 1 by omega)
  have hc : edgeCut Prism.network.paid {(b,i)} ∩ P = ∅ := by
    rw [paid_singleton]
    refine eq_empty_of_forall_notMem fun e he => ?_
    obtain ⟨he,hP⟩ := mem_inter.mp he
    obtain ⟨_,hb,hne⟩ := mem_filter.mp he
    have hij : e = (c,i) := mem_singleton.mp (hsub (mem_filter.mpr ⟨hP,hb⟩))
    apply hne
    exact (show e.2 = i from congrArg Prod.snd hij)
  have h := hp _ (isNonTrivialCut_singleton Prism.instance_ok.1 (b,i))
  rw [free_singleton] at h
  change _ ≤ _ + (edgeCut Prism.network.paid {(b,i)} ∩ P).card at h
  rw [hc,card_empty] at h
  omega

theorem integralSet_optimal (r : ℕ) {P : Finset Paid}
    (hp : (network r).UniformFeasible (2 * r + 2) P) : 4 ≤ P.card := by
  have h : (row P false).card + (row P true).card = P.card := by
    simpa [row] using card_filter_add_card_filter_not (s := P) (fun e => e.1 = false)
  rw [← h]
  exact Nat.add_le_add (triangle_bound r hp false) (triangle_bound r hp true)

/-- The same six-vertex witness attains the ratio 4/3 for every positive even demand. -/
theorem exact_optima (r : ℕ) :
    (network r).UniformFeasible (2 * r + 2) integralSet ∧ integralSet.card = 4 ∧
    (∀ P, (network r).UniformFeasible (2 * r + 2) P → 4 ≤ P.card) ∧
    (network r).UniformLP (2 * r + 2) halfPoint ∧ Half.HalfIntegral halfPoint ∧
    (∑ e, halfPoint e) = 3 ∧ (∀ x, (network r).UniformLP (2 * r + 2) x → 3 ≤ ∑ e, x e) :=
  ⟨integralSet_feasible r,Prism.integralSet_card,fun _ => integralSet_optimal r,
    halfPoint_feasible r,fun _ => .inr (.inl rfl),Prism.halfPoint_sum,fun _ => halfPoint_optimal r⟩

end MAP.EvenPrism
