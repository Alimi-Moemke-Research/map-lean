/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SparseCharge
public import MAP.MarkedCuts
import MAP.ForestPaths
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Endpoint charges for marked three-edge cuts

For an unmatched vertex the ordinary charge decreases by one third.
If its singleton is marked, its three medium incidences and lack of
large incidences permit a further decrease of one third.
-/

@[expose] public section
noncomputable section
namespace MAP.Sparse

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype F] [Fintype E] [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : Network V F E) (x : E → ℝ) (t : ℝ)

/-- The three endpoint counts forced by a designated singleton. -/
theorem singleton_counts {A : Finset E} {v : V} (hv : Designated G x t A {v}) :
    (incidence G.free v).card = 0 ∧ count G (medium x t) v = 3 ∧
      count G (large x t) v = 0 := by
  obtain ⟨_,hf,hb,_⟩ := hv
  rw [fixed,Forest.singleton_cut G.free G.free_loopless,
    Forest.singleton_cut G.paid G.paid_loopless] at hf
  rw [boundary,Forest.singleton_cut G.paid G.paid_loopless] at hb
  have hl : count G (large x t) v ≤ (incidence G.paid v ∩ (large x t ∪ A)).card := by
    refine card_le_card ?_
    intro e he
    exact mem_inter.mpr ⟨(mem_inter.mp he).1,mem_union_left _ (mem_inter.mp he).2⟩
  exact ⟨by omega,hb,by omega⟩

/-- The sharpened incidence estimate in Appendix D. The set J need only
consist of vertices whose singleton cuts are designated. -/
theorem sharp_charge_bound (hi : G.IsInstance) (hx : G.LPFeasible x)
    (ht : 0 < t) (ht' : t ≤ 1 / 4) {A : Finset E} (J : Finset V)
    (hJ : ∀ v ∈ J, Designated G x t A {v}) :
    ((large x t).card : ℝ) + 2 / 3 * ((medium x t).card : ℝ) ≤
      4 / 3 * (m G : ℝ) + ((P G x : ℝ) + N G x t -
        ((Fintype.card V : ℝ) - 2 * Fintype.card F) - J.card) / 3 + excess G x / t := by
  let r := fun v => 2 - (incidence G.free v).card
  let l := count G (large x t)
  let a := count G (medium x t)
  let s := fun v => degree G x v - (l v + a v)
  let n := fun v => if v ∈ (irregular G x t).filter (fun w => degree G x w ≤ 2) then 1 else 0
  let j := fun v => if v ∈ J then 1 else 0
  have hd (v : V) : l v + a v + s v = degree G x v :=
    Nat.add_sub_of_le (classes_degree_le G x t ht ht' v)
  have hr (v : V) : (r v : ℝ) = 2 - ((incidence G.free v).card : ℝ) := by
    have := hi.2.1 v
    rw [show r v = 2 - (incidence G.free v).card from rfl,Nat.cast_sub (by omega)]
    norm_num
  refine MarkedCuts.sum_endpoints univ r l a s n j (G.excess x) ht ht'
    (fun v _ => G.excess_nonneg hi.1 hx.2 v) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (sum_count G _) (sum_count G _) ?_ ?_ ?_ (sum_vertex_excess G x hi.2.1)
  · intro v _
    have := hi.2.1 v
    unfold r
    omega
  · intro v _
    rw [hr]
    unfold l a
    linarith only [classes_mass_le G x t (fun i => (hx.1 i).1) v]
  · intro v _ hr' hd' hl hs
    rw [hd] at hd'
    have hsum := hd v
    unfold r at hr'
    unfold l a at hsum
    unfold l at hl
    have hir : ¬ Regular G x t v := by
      rintro ⟨_,h⟩
      omega
    have hm : v ∈ (irregular G x t).filter (fun w => degree G x w ≤ 2) :=
      mem_filter.mpr ⟨(mem_irregular G x t).mpr hir,hd'.le⟩
    simp [n,hm]
  · intro v _
    unfold j
    split <;> omega
  · intro v _ hj
    have hv : v ∈ J := by
      by_contra hn
      simp [j,hn] at hj
    obtain ⟨hf,ha,hl⟩ := singleton_counts G x t (hJ v hv)
    exact ⟨by simp [r,hf],ha,hl⟩
  · rw [card_univ,m_cast G hi.2.1]
    ring
  · simp only [hr,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,sum_free_incidence,
      m_cast G hi.2.1]
    ring
  · simp_rw [hd]
    rw [P,Nat.cast_sum]
  · simp [n,N]
  · simp [j]

end MAP.Sparse
