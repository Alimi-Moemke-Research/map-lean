/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LaminarCount
public import MAP.TightRowsCore
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import MAP.EvenCuts
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Counting independent tight shores in Jain's rounding argument

The potential of a shore counts its internal paid labels and adds
the fractional paid weight of its boundary. Each paid label supplies
weight x at each endpoint and weight 1 − 2x when both endpoints belong
to the shore. If 0 < x < 1/2, all three quantities are positive.

The potential of independent tight shores increases by at least one
from the sum over their children. At the roots the total is strictly
less than the number of paid labels. Fixed labels only enter the proof
through the integrality of each residual demand.
-/

@[expose] public section
noncomputable section
namespace MAP.TightRows

open Finset MAP.Laminar Cslib.Multigraph

variable {V F E : Type} [DecidableEq V] {D L : Finset (Finset V)} {S : Finset V}

private def inside (A S : Finset V) : ℝ := if A ⊆ S then 1 else 0

/-- At most one member of a disjoint family can contain a given
nonempty set of endpoints. -/
private theorem inside_sum_le (hd : (D : Set (Finset V)).PairwiseDisjoint id)
    (hs : ∀ T ∈ D, T ⊆ S) {A : Finset V} (ha : A.Nonempty) :
    (∑ T ∈ D, inside A T) ≤ inside A S := by
  by_cases h : ∃ T ∈ D, A ⊆ T
  · obtain ⟨T,ht,hat⟩ := h
    rw [sum_eq_single_of_mem T ht]
    · simp [inside,hat,hat.trans (hs T ht)]
    · intro U hu hne
      obtain ⟨v,hv⟩ := ha
      have hn : ¬ A ⊆ U := fun h =>
        disjoint_left.mp (hd hu ht hne) (h hv) (hat hv)
      simp [inside,hn]
  · have hz (T : Finset V) (ht : T ∈ D) : inside A T = 0 :=
      ite_eq_right (fun hs => h ⟨T,ht,hs⟩)
    rw [sum_eq_zero hz,inside]
    split <;> simp

private theorem combine {a b c d t : ℝ} (ht : 0 < t ∧ t < 1 / 2)
    (hi : a ≤ c) (he : 2 * a + b ≤ 2 * c + d) :
    a + b * t ≤ c + d * t ∧ (b ≠ d → a + b * t < c + d * t) := by
  rcases hi.eq_or_lt with h | h
  · have hb : b ≤ d := by linarith only [he,h]
    exact ⟨add_le_add h.le (mul_le_mul_of_nonneg_right hb ht.1.le),
      fun hn => add_lt_add_of_le_of_lt h.le (mul_lt_mul_of_pos_right (lt_of_le_of_ne hb hn) ht.1)⟩
  · have ht' : 0 < 1 - 2 * t := by linarith only [ht.2]
    have h1 := mul_le_mul_of_nonneg_right he ht.1.le
    have h2 := mul_lt_mul_of_pos_right h ht'
    have h3 : a + b * t < c + d * t := by linarith only [h1,h2]
    exact ⟨h3.le,fun _ => h3⟩

variable [Fintype V] [Fintype E] [DecidableEq E] {G : Network V F E} {x : E → ℝ}

/-- The two endpoint indicators count each internal label twice and
each crossing label once. -/
private theorem endpoint_count {a b : V} {e : E} (he : G.paid e = s(a,b)) (S : Finset V) :
    2 * inside (G.paid e).toFinset S + row G S e = inside {a} S + inside {b} S := by
  have h : (G.paid e).toFinset ⊆ S ↔ a ∈ S ∧ b ∈ S := by
    rw [he]
    exact ⟨fun h => ⟨h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)),
      h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right ..))⟩,by
        rintro ⟨ha,hb⟩ v hv
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with rfl | rfl <;> assumption⟩
  simp only [inside,row,h,singleton_subset_iff,EvenCuts.mem_cut_of_eq he]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha,hb,one_add_one_eq_two]

private def credit (G : Network V F E) (x : E → ℝ) (S : Finset V) (e : E) : ℝ :=
  inside (G.paid e).toFinset S + row G S e * x e

private def potential (G : Network V F E) (x : E → ℝ) (S : Finset V) : ℝ :=
  ∑ e, credit G x S e

private theorem credit_sum (hx : ∀ e, 0 < x e ∧ x e < 1 / 2)
    (hd : (D : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ T ∈ D, T ⊆ S) (e : E) :
    (∑ T ∈ D, credit G x T e) ≤ credit G x S e ∧
      ((∑ T ∈ D, row G T e) ≠ row G S e → (∑ T ∈ D, credit G x T e) < credit G x S e) := by
  obtain ⟨a,b,he⟩ : ∃ a b, G.paid e = s(a,b) := by
    obtain ⟨a,b⟩ := G.paid e
    exact ⟨a,b,rfl⟩
  have hn : (G.paid e).toFinset.Nonempty := by
    rw [he]
    exact ⟨a,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left ..)⟩
  simp only [credit,sum_add_distrib,← sum_mul]
  apply combine (hx e) (inside_sum_le hd hs hn)
  rw [mul_sum,← sum_add_distrib]
  simp only [endpoint_count he,sum_add_distrib]
  exact add_le_add (inside_sum_le hd hs (singleton_nonempty a))
    (inside_sum_le hd hs (singleton_nonempty b))

private theorem potential_strict (hx : ∀ e, 0 < x e ∧ x e < 1 / 2)
    (hd : (D : Set (Finset V)).PairwiseDisjoint id) (hs : ∀ T ∈ D, T ⊆ S)
    (hr : (∑ T ∈ D, row G T) ≠ row G S) :
    (∑ T ∈ D, potential G x T) < potential G x S := by
  unfold potential
  rw [sum_comm]
  obtain ⟨e,he⟩ := Function.ne_iff.mp hr
  simp only [Finset.sum_apply] at he
  exact sum_lt_sum (fun e _ => (credit_sum hx hd hs e).1)
    ⟨e,mem_univ _,(credit_sum hx hd hs e).2 he⟩

private theorem row_univ (G : Network V F E) : row G univ = 0 := by
  ext e
  simp [row,mem_edgeCut]

private theorem potential_univ (G : Network V F E) (x : E → ℝ) :
    potential G x univ = Fintype.card E := by
  simp [potential,credit,inside,row_univ]

variable (hl : IsLaminar L) (hi : LinearIndepOn ℝ (row G) (↑L : Set (Finset V)))

include hi in
private theorem child_rows_ne (hS : S ∈ L) :
    (∑ T ∈ children L S, row G T) ≠ row G S := by
  intro he
  apply hi.notMem_span hS
  rw [← he]
  refine Submodule.sum_mem _ ?_
  intro T ht
  apply Submodule.subset_span
  exact Set.mem_image_of_mem _ ⟨children_subset _ _ ht,(child_ssubset ht).ne⟩

include hi in
private theorem root_rows_ne (hn : L.Nonempty) :
    (∑ T ∈ roots L, row G T) ≠ row G univ := by
  obtain ⟨S,hs⟩ := roots_nonempty hn
  obtain ⟨e,he⟩ := Function.ne_iff.mp (hi.ne_zero (roots_subset _ hs))
  have hp : 0 < row G S e := by
    change row G S e ≠ 0 at he
    exact lt_of_le_of_ne (by unfold row; split <;> simp) he.symm
  have hpos : 0 < ∑ T ∈ roots L, row G T e :=
    hp.trans_le (single_le_sum (fun T _ => show 0 ≤ row G T e by unfold row; split <;> simp) hs)
  intro h
  rw [row_univ] at h
  have hz := congrFun h e
  simp only [Finset.sum_apply,Pi.zero_apply] at hz
  exact hpos.ne hz.symm

variable [Fintype F] {k : ℕ} (ht : ∀ S ∈ L, Tight G x k S)
    (hx : ∀ e, 0 < x e ∧ x e < 1 / 2)

private def integralValue (G : Network V F E) (k : ℕ) (S : Finset V) : ℤ :=
  ((univ.filter fun e => (G.paid e).toFinset ⊆ S).card : ℤ) + k - (edgeCut G.free S).card

private theorem potential_eq (hS : Tight G x k S) :
    potential G x S = (integralValue G k S : ℝ) := by
  have h := hS.2
  rw [capacity_eq] at h
  simp only [potential,credit,inside,sum_add_distrib,sum_boole,integralValue]
  push_cast
  linarith

include hl hi ht hx in
private theorem node_gain (hS : S ∈ L) :
    1 + ∑ T ∈ children L S, potential G x T ≤ potential G x S := by
  have hp := potential_strict hx (children_disjoint hl S)
    (fun _ hT => (child_ssubset hT).1) (child_rows_ne hi hS)
  have hc : ∑ T ∈ children L S, potential G x T =
      ((∑ T ∈ children L S, integralValue G k T : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    exact sum_congr rfl fun T hT => potential_eq (ht T (children_subset _ _ hT))
  rw [hc,potential_eq (ht S hS)] at hp ⊢
  have hlt : ∑ T ∈ children L S, integralValue G k T < integralValue G k S := by
    exact_mod_cast hp
  rw [add_comm]
  exact_mod_cast Int.add_one_le_of_lt hlt

/-- If all paid variables lie strictly between zero and one half, an
independent laminar family of tight cuts cannot have full column rank. -/
theorem jain_count (hx : ∀ e, 0 < x e ∧ x e < 1 / 2)
    (hl : IsLaminar L) (ht : ∀ S ∈ L, Tight G x k S)
    (hi : LinearIndepOn ℝ (row G) (↑L : Set (Finset V))) (he : Nonempty E) :
    L.card < Fintype.card E := by
  by_cases hn : L.Nonempty
  · have hb := sum_le_sum fun S hS => node_gain hl hi ht hx hS
    have hc := sum_nodes hl (fun S hS => (ht S hS).1.1) (potential G x)
    have hr := potential_strict hx (roots_disjoint hl)
      (fun S _ => subset_univ S) (root_rows_ne hi hn)
    rw [potential_univ] at hr
    rw [sum_add_distrib,hc] at hb
    have hle := le_of_add_le_add_right hb
    have hlt : (L.card : ℝ) < Fintype.card E := by simpa using hle.trans_lt hr
    exact_mod_cast hlt
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Fintype.card_pos_iff.mpr he

end MAP.TightRows
end
