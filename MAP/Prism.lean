/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharpness of half-integral rounding on the triangular prism

The two triangles are indexed by a Boolean. A triangle edge is labelled
by the corner opposite to it. The free matching joins corresponding corners.
We count the contributions of the two triangles separately to every cut.
-/

@[expose] public section
namespace MAP.Prism

open Finset Cslib.Multigraph Cslib.WeightedCut

abbrev Vertex := Bool × Fin 3
abbrev Paid := Bool × Fin 3

def network : Network Vertex (Fin 3) Paid where
  free i := s((false,i),(true,i))
  paid e := s((e.1,e.2 + 1),(e.1,e.2 + 2))
  free_loopless i := by simp [Sym2.mk_isDiag_iff]
  paid_loopless e := by
    have h : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
    simp [Sym2.mk_isDiag_iff,h]

noncomputable def halfPoint (_ : Paid) : ℝ := 1 / 2

/-- Select the two edges through corner zero in each triangle. -/
def integralSet : Finset Paid := univ.filter (fun e => e.2 ≠ 0)

theorem card_vertex : Fintype.card Vertex = 6 := by
  simp [Vertex]

theorem simple : Function.Injective (Sum.elim network.free network.paid) := by
  suffices ∀ x y, Sum.elim network.free network.paid x =
      Sum.elim network.free network.paid y → x = y from fun _ _ => this _ _
  decide

theorem perfect (v : Vertex) : (incidence network.free v).card = 1 := by
  have he : incidence network.free v = {v.2} := by
    ext i
    rcases v with ⟨b,j⟩
    cases b <;> simp [network,Sym2.mem_iff,Sym2.mk_isDiag_iff,eq_comm]
  rw [he,card_singleton]

private def row (L : Finset Paid) (b : Bool) : Finset Paid := L.filter (fun e => e.1 = b)

private theorem row_cards (L : Finset Paid) :
    (row L false).card + (row L true).card = L.card := by
  simpa [row] using card_filter_add_card_filter_not (s := L) (fun e => e.1 = false)

private theorem crossing {I : Type} [Fintype I] (ends : I → Sym2 Vertex)
    (S : Finset Vertex) {i : I} {a b : Vertex} (h : ends i = s(a,b)) :
    i ∈ edgeCut ends S ↔ ¬ (a ∈ S ↔ b ∈ S) := by
  simp only [mem_edgeCut,h,Sym2.eq_iff,mem_compl]
  constructor
  · rintro ⟨x,hx,y,hy,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ he
    · exact hy (he.mp hx)
    · exact hy (he.mpr hx)
  · intro hn
    by_cases ha : a ∈ S
    · exact ⟨a,ha,b,fun hb => hn (iff_of_true ha hb),.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b,Classical.byContradiction fun hb => hn (iff_of_false ha hb),a,ha,.inr ⟨rfl,rfl⟩⟩

private theorem rung_cross (S : Finset Vertex) (i : Fin 3) :
    i ∈ edgeCut network.free S ↔ ¬ ((false,i) ∈ S ↔ (true,i) ∈ S) :=
  crossing network.free S rfl

private theorem paid_cross (S : Finset Vertex) (b : Bool) (i : Fin 3) :
    (b,i) ∈ edgeCut network.paid S ↔ ¬ ((b,i+1) ∈ S ↔ (b,i+2) ∈ S) :=
  crossing network.paid S rfl

private def Whole (S : Finset Vertex) (b : Bool) : Prop :=
  ∀ i : Fin 3, (b,i) ∈ S ↔ (b,0) ∈ S

/-- A split triangle has two distinct crossing edges. -/
private theorem two_crossings {S : Finset Vertex} {b : Bool} (h : ¬ Whole S b) :
    ∃ i j : Fin 3, i ≠ j ∧ (b,i) ∈ edgeCut network.paid S ∧ (b,j) ∈ edgeCut network.paid S := by
  by_cases h₁ : (b,1) ∈ S ↔ (b,0) ∈ S
  · have h₂ : ¬ ((b,2) ∈ S ↔ (b,0) ∈ S) := by
      intro he
      apply h
      intro i
      have hall : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases hall i with rfl | rfl | rfl
      · exact Iff.rfl
      · exact h₁
      · exact he
    refine ⟨0,1,by decide,(paid_cross _ _ _).mpr ?_,(paid_cross _ _ _).mpr h₂⟩
    exact fun he => h₂ (he.symm.trans h₁)
  by_cases h₂ : (b,2) ∈ S ↔ (b,0) ∈ S
  · refine ⟨0,2,by decide,(paid_cross _ _ _).mpr ?_,(paid_cross _ _ _).mpr ?_⟩
    · exact fun he => h₁ (he.trans h₂)
    · exact fun he => h₁ he.symm
  exact ⟨1,2,by decide,(paid_cross _ _ _).mpr h₂,(paid_cross _ _ _).mpr fun he => h₁ he.symm⟩

private theorem split_cost {S : Finset Vertex} {b : Bool} (h : ¬ Whole S b) :
    2 ≤ (row (edgeCut network.paid S) b).card ∧
    1 ≤ (row (edgeCut network.paid S ∩ integralSet) b).card := by
  obtain ⟨i,j,hij,hi,hj⟩ := two_crossings h
  constructor
  · have he : (b,i) ≠ (b,j) := by simp [hij]
    rw [← card_pair he]
    exact card_le_card (insert_subset (mem_filter.mpr ⟨hi,rfl⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj,rfl⟩)))
  · apply card_pos.mpr
    by_cases hz : i = 0
    · exact ⟨(b,j),mem_filter.mpr ⟨mem_inter.mpr ⟨hj,mem_filter.mpr
        ⟨mem_univ _,fun he => hij (hz.trans he.symm)⟩⟩,rfl⟩⟩
    · exact ⟨(b,i),mem_filter.mpr ⟨mem_inter.mpr ⟨hi,mem_filter.mpr ⟨mem_univ _,hz⟩⟩,rfl⟩⟩

/-- A nontrivial cut leaving both triangles whole crosses all three rungs. -/
private theorem whole_cost {S : Finset Vertex} (hs : IsNonTrivialCut S)
    (hl : Whole S false) (hr : Whole S true) : (edgeCut network.free S).card = 3 := by
  have he : edgeCut network.free S = univ := by
    refine eq_univ_of_forall fun i => (rung_cross S i).mpr fun hi => ?_
    have hall : ∀ v : Vertex, v ∈ S ↔ (false,0) ∈ S := by
      rintro ⟨b,j⟩
      cases b
      · exact hl j
      · exact (hr j).trans ((hr i).symm.trans (hi.symm.trans (hl i)))
    obtain ⟨v,hv⟩ := hs.1
    exact hs.2 (eq_univ_of_forall fun u => (hall u).mpr ((hall v).mp hv))
  rw [he,card_univ,Fintype.card_fin]

private theorem no_rungs {S : Finset Vertex} (hs : IsNonTrivialCut S)
    (hz : (edgeCut network.free S).card = 0) : ¬ Whole S false ∧ ¬ Whole S true := by
  have h : ∀ i : Fin 3, (false,i) ∈ S ↔ (true,i) ∈ S := by
    intro i
    by_contra hn
    have hh := (rung_cross S i).mpr hn
    rw [card_eq_zero.mp hz] at hh
    exact notMem_empty _ hh
  have hne (hl : Whole S false) (hr : Whole S true) : False := by
    have := whole_cost hs hl hr
    omega
  exact ⟨fun hl => hne hl (fun i => (h i).symm.trans ((hl i).trans (h 0))),
    fun hr => hne (fun i => (h i).trans ((hr i).trans (h 0).symm)) hr⟩

/-- The first inequality counts half-units and the second counts selected labels. -/
private theorem cut_counts (S : Finset Vertex) (hs : IsNonTrivialCut S) :
    4 ≤ 2 * (edgeCut network.free S).card + (edgeCut network.paid S).card ∧
    2 ≤ (edgeCut network.free S).card + (edgeCut network.paid S ∩ integralSet).card := by
  have h₁ := row_cards (edgeCut network.paid S)
  have h₂ := row_cards (edgeCut network.paid S ∩ integralSet)
  by_cases hz : (edgeCut network.free S).card = 0
  · obtain ⟨hl,hr⟩ := no_rungs hs hz
    obtain ⟨a,b⟩ := split_cost hl
    obtain ⟨c,d⟩ := split_cost hr
    omega
  by_cases hl : Whole S false
  · by_cases hr : Whole S true
    · have := whole_cost hs hl hr
      omega
    · obtain ⟨a,b⟩ := split_cost hr
      omega
  · obtain ⟨a,b⟩ := split_cost hl
    omega

theorem halfPoint_feasible : network.LPFeasible halfPoint := by
  refine ⟨fun _ => by norm_num [halfPoint],fun S hs => ?_⟩
  have hc : (4 : ℝ) ≤ 2 * ((edgeCut network.free S).card : ℝ) +
      (edgeCut network.paid S).card := by exact_mod_cast (cut_counts S hs).1
  simp only [halfPoint,sum_const,nsmul_eq_mul]
  linarith

theorem integralSet_feasible : network.Feasible integralSet :=
  fun S hs => (cut_counts S hs).2

theorem instance_ok : network.IsInstance := by
  refine ⟨by rw [card_vertex]; decide,fun v => (perfect v).le,?_⟩
  intro S hs
  rw [inter_univ]
  exact (integralSet_feasible S hs).trans
    (Nat.add_le_add_left (card_le_card inter_subset_left) _)

theorem halfPoint_sum : ∑ e, halfPoint e = 3 := by
  simp only [halfPoint,sum_const,card_univ,nsmul_eq_mul]
  norm_num [Paid]

theorem halfPoint_optimal {x : Paid → ℝ} (hx : network.LPFeasible x) :
    3 ≤ ∑ e, x e := by
  have hh := network.degree_bound instance_ok.1 hx.2
  rw [card_vertex,Fintype.card_fin] at hh
  norm_num at hh
  exact hh

theorem integralSet_card : integralSet.card = 4 := by decide

/-- At most one selected edge on a triangle would leave its opposite
corner with only the free rung. -/
private theorem two_per_triangle {P : Finset Paid} (hp : network.Feasible P) (b : Bool) :
    2 ≤ (row P b).card := by
  by_contra hn
  obtain ⟨⟨c,i⟩,hsub⟩ := card_le_one_iff_subset_singleton.mp
    (show (row P b).card ≤ 1 by omega)
  have hc : edgeCut network.paid {(b,i)} ∩ P = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨d,j⟩ he
    obtain ⟨he,hP⟩ := mem_inter.mp he
    rw [paid_cross] at he
    have hd : d = b := by
      by_contra hne
      simp [hne] at he
    have hj : j = i := congrArg Prod.snd
      (mem_singleton.mp (hsub (mem_filter.mpr ⟨hP,hd⟩)))
    subst d j
    have hne : ∀ t : Fin 3, t + 1 ≠ t ∧ t + 2 ≠ t := by decide
    simp [(hne i).1,(hne i).2] at he
  have hf : edgeCut network.free {(b,i)} = {i} := by
    ext j
    rw [rung_cross]
    cases b <;> simp
  have hh := hp _ (isNonTrivialCut_singleton instance_ok.1 (b,i))
  rw [hc,hf,card_empty,card_singleton] at hh
  omega

theorem integralSet_optimal {P : Finset Paid} (hp : network.Feasible P) : 4 ≤ P.card := by
  rw [← row_cards P]
  exact Nat.add_le_add (two_per_triangle hp false) (two_per_triangle hp true)

/-- The triangular prism is a simple matching instance with exact ratio 4/3. -/
theorem exact_optima :
    network.IsInstance ∧
    Function.Injective (Sum.elim network.free network.paid) ∧
    (∀ v, (incidence network.free v).card = 1) ∧
    network.Feasible integralSet ∧ integralSet.card = 4 ∧
    (∀ P, network.Feasible P → 4 ≤ P.card) ∧
    network.LPFeasible halfPoint ∧ (∀ e, halfPoint e = 1 / 2) ∧
    (∑ e, halfPoint e) = 3 ∧ (∀ x, network.LPFeasible x → 3 ≤ ∑ e, x e) :=
  ⟨instance_ok,simple,perfect,integralSet_feasible,integralSet_card,
    fun _ => integralSet_optimal,halfPoint_feasible,fun _ => rfl,halfPoint_sum,
    fun _ => halfPoint_optimal⟩

/-- No factor strictly below 4/3 suffices even for all-half inputs. -/
theorem gap_witness {c : ℝ} (hc : c < 4 / 3) :
    network.IsInstance ∧ network.LPFeasible halfPoint ∧ (∀ e, halfPoint e = 1 / 2) ∧
    ∀ P, network.Feasible P → c * (∑ e, halfPoint e) < P.card := by
  refine ⟨instance_ok,halfPoint_feasible,fun _ => rfl,fun P hp => ?_⟩
  rw [halfPoint_sum]
  have h : (4 : ℝ) ≤ P.card := by exact_mod_cast integralSet_optimal hp
  linarith

end MAP.Prism
