/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Sharpness at half a unit of excess for a free path forest

Three paid triangles have two edges per triangle in an optimal integral
solution. The four free paths have lengths two, one, one, one. Each paid
corner has an incidence lower bound of one, including the internal
vertex of the longer free path, where a nonsingleton shore is needed.
-/

@[expose] public section
namespace MAP.ForestThreshold

open Finset Cslib.Multigraph Cslib.WeightedCut

abbrev Vertex := Fin 3 × Fin 3
abbrev Paid := Fin 3 × Fin 3

/-- Each paid label names a triangle and its opposite corner. -/
def network : Network Vertex (Fin 5) Paid where
  free
    | 0 => s((0,0),(2,0))
    | 1 => s((2,0),(0,1))
    | 2 => s((1,0),(2,1))
    | 3 => s((1,1),(2,2))
    | 4 => s((0,2),(1,2))
  paid e := s((e.1,e.2 + 1),(e.1,e.2 + 2))
  free_loopless := by decide
  paid_loopless e := by
    have h : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
    simp [Sym2.mk_isDiag_iff,h]

/-- A path decomposition, given by the ordered vertices on each path. -/
def paths : List (List Vertex) :=
  [[(0,0),(2,0),(0,1)],[(1,0),(2,1)],[(1,1),(2,2)],[(0,2),(1,2)]]

/-- Each vertex occurs exactly once and the free labels are precisely the
consecutive pairs of vertices, in the given order. -/
def PathPartition {V : Type} [Fintype V] {n : ℕ} (ends : Fin n → Sym2 V)
    (ps : List (List V)) : Prop :=
  (∀ p ∈ ps, p ≠ []) ∧ ps.flatten.Nodup ∧ (∀ v : V, v ∈ ps.flatten) ∧
  ps.flatMap (fun p => List.zipWith (fun a b => s(a,b)) p p.tail) =
    (List.finRange n).map ends

theorem path_forest : PathPartition network.free paths ∧ paths.length = 4 := by
  unfold PathPartition
  decide

theorem simple : Function.Injective (Sum.elim network.free network.paid) := by
  suffices ∀ x y, Sum.elim network.free network.paid x =
      Sum.elim network.free network.paid y → x = y from fun _ _ => this _ _
  decide

noncomputable def halfPoint (_ : Paid) : ℝ := 1 / 2

def integralSet : Finset Paid := univ.filter (fun e => e.2 ≠ 0)

/-- At the center of the length-two path, include the first triangle. -/
def shore (v : Vertex) : Finset Vertex :=
  if v = (2,0) then {(2,0),(0,0),(0,1),(0,2)} else {v}

private theorem shore_properties :
    ∀ v, IsNonTrivialCut (shore v) ∧ (edgeCut network.free (shore v)).card = 1 ∧
      edgeCut network.paid (shore v) = edgeCut network.paid {v} := by
  unfold IsNonTrivialCut
  decide

theorem halfPoint_sum : ∑ e, halfPoint e = 9/2 := by
  simp only [halfPoint,sum_const,card_univ,nsmul_eq_mul]
  norm_num [Paid]

theorem halfPoint_optimal {x : Paid → ℝ} (hx : network.LPFeasible x) :
    9/2 ≤ ∑ e, x e := by
  have hh (v : Vertex) : (1 : ℝ) ≤ ∑ e ∈ edgeCut network.paid {v}, x e := by
    obtain ⟨hs,hf,hp⟩ := shore_properties v
    have h := hx.2 _ hs
    rw [hf,hp,Nat.cast_one] at h
    linarith
  have hall := sum_le_sum (s := univ) (fun v _ => hh v)
  rw [Network.sum_singletons _ network.paid_loopless] at hall
  norm_num [Vertex] at hall
  linarith

theorem integralSet_card : integralSet.card = 6 := by decide

private theorem two_per_triangle {P : Finset Paid} (hp : network.Feasible P) (b : Fin 3) :
    2 ≤ (P.filter fun e => e.1 = b).card := by
  by_contra hn
  obtain ⟨⟨c,i⟩,hsub⟩ := card_le_one_iff_subset_singleton.mp
    (show (P.filter fun e => e.1 = b).card ≤ 1 by omega)
  obtain ⟨hs,hf,hq⟩ := shore_properties (b,i)
  have hc : edgeCut network.paid {(b,i)} ∩ P = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨d,j⟩ he
    obtain ⟨he,hP⟩ := mem_inter.mp he
    rw [MAP.EvenCuts.mem_cut_of_eq
      (show network.paid (d,j) = s((d,j+1),(d,j+2)) from rfl)] at he
    have hd : d = b := by
      by_contra hne
      simp [hne] at he
    have hj : j = i := congrArg Prod.snd
      (mem_singleton.mp (hsub (mem_filter.mpr ⟨hP,hd⟩)))
    subst d j
    have hne : ∀ t : Fin 3, t + 1 ≠ t ∧ t + 2 ≠ t := by decide
    simp [(hne i).1,(hne i).2] at he
  have hh := hp _ hs
  rw [hf,hq,hc,card_empty] at hh
  omega

theorem integralSet_optimal {P : Finset Paid} (hp : network.Feasible P) : 6 ≤ P.card := by
  have h := sum_le_sum (s := univ) fun b _ => two_per_triangle hp b
  rw [sum_card_fiberwise_eq_card_filter] at h
  simpa using h

private def δ (a b : Bool) : ℕ := if a = b then 0 else 1

private def triangle (a b c : Bool) : ℕ := δ b c + δ c a + δ a b
private def path (a b c : Bool) : ℕ := δ c a + δ a b

set_option maxHeartbeats 600000 in
set_option synthInstance.maxSize 50000 in
/-- Only the nine membership bits are needed. The first count is for
all paid links, the second omits the edge opposite corner zero. -/
private theorem counts :
    ∀ a b c d e f g h i : Bool,
      let r := δ a g + δ g b + δ d h + δ e i + δ c f
      (a = b ∧ a = c ∧ a = d ∧ a = e ∧ a = f ∧ a = g ∧ a = h ∧ a = i) ∨
      (4 ≤ 2 * r + (triangle a b c + triangle d e f + triangle g h i) ∧
       2 ≤ r + (path a b c + path d e f + path g h i)) := by
  decide +kernel

private def bit (S : Finset Vertex) (v : Vertex) : Bool := decide (v ∈ S)

private theorem indicator {I : Type} [Fintype I] [DecidableEq I] (ends : I → Sym2 Vertex)
    (S : Finset Vertex) {i : I} {a b : Vertex} (h : ends i = s(a,b)) :
    (if i ∈ edgeCut ends S then 1 else 0 : ℕ) = δ (bit S a) (bit S b) := by
  simp only [MAP.EvenCuts.mem_cut_of_eq h,δ,bit,decide_eq_decide]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> simp [ha,hb]

private theorem cut_counts (S : Finset Vertex) (hs : IsNonTrivialCut S) :
    4 ≤ 2 * (edgeCut network.free S).card + (edgeCut network.paid S).card ∧
    2 ≤ (edgeCut network.free S).card + (edgeCut network.paid S ∩ integralSet).card := by
  have hc := counts (bit S (0,0)) (bit S (0,1)) (bit S (0,2))
    (bit S (1,0)) (bit S (1,1)) (bit S (1,2))
    (bit S (2,0)) (bit S (2,1)) (bit S (2,2))
  rcases hc with h | h
  · have all (v : Vertex) : (0,0) ∈ S ↔ v ∈ S := by
      rw [← decide_eq_decide]
      change bit S (0,0) = bit S v
      have idx : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
      rcases v with ⟨i,j⟩
      rcases idx i with rfl | rfl | rfl <;> rcases idx j with rfl | rfl | rfl <;>
        first | rfl | assumption
    obtain ⟨v,hv⟩ := hs.1
    exact (hs.2 (eq_univ_of_forall fun u => (all u).mp ((all v).mpr hv))).elim
  have cards {I : Type} [Fintype I] [DecidableEq I] (T : Finset I) :
      T.card = ∑ i, if i ∈ T then 1 else 0 := by simp
  have free : (edgeCut network.free S).card =
      δ (bit S (0,0)) (bit S (2,0)) + δ (bit S (2,0)) (bit S (0,1)) +
      δ (bit S (1,0)) (bit S (2,1)) + δ (bit S (1,1)) (bit S (2,2)) +
      δ (bit S (0,2)) (bit S (1,2)) := by
    rw [cards,Fin.sum_univ_five]
    simp only [indicator network.free S (show network.free 0 = s((0,0),(2,0)) from rfl),
      indicator network.free S (show network.free 1 = s((2,0),(0,1)) from rfl),
      indicator network.free S (show network.free 2 = s((1,0),(2,1)) from rfl),
      indicator network.free S (show network.free 3 = s((1,1),(2,2)) from rfl),
      indicator network.free S (show network.free 4 = s((0,2),(1,2)) from rfl)]
  have paid (b i : Fin 3) := indicator network.paid S
    (show network.paid (b,i) = s((b,i+1),(b,i+2)) from rfl)
  have pick (b i : Fin 3) :
      (if (b,i) ∈ edgeCut network.paid S ∩ integralSet then 1 else 0 : ℕ) =
      if i ≠ 0 then δ (bit S (b,i+1)) (bit S (b,i+2)) else 0 := by
    rw [← paid]
    by_cases h : i = 0 <;> simp [h,integralSet]
  rw [free,cards (edgeCut network.paid S),cards (edgeCut network.paid S ∩ integralSet)]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_three,paid,pick,ne_eq,not_true_eq_false,
    ite_false,show (1 : Fin 3) ≠ 0 from by decide,show (2 : Fin 3) ≠ 0 from by decide,
    not_false_eq_true,ite_true,zero_add]
  exact h

theorem halfPoint_feasible : network.LPFeasible halfPoint := by
  refine ⟨fun _ => by norm_num [halfPoint],fun S hs => ?_⟩
  have hc : (4 : ℝ) ≤ 2 * ((edgeCut network.free S).card : ℝ) +
      (edgeCut network.paid S).card := by exact_mod_cast (cut_counts S hs).1
  simp only [halfPoint,sum_const,nsmul_eq_mul]
  linarith

theorem integralSet_feasible : network.Feasible integralSet :=
  fun S hs => (cut_counts S hs).2

/-- This simple graph has four mandatory paths, LP optimum 9/2 and
integral optimum 6. Thus equality at excess 1/2 is already too much
for the bound floor((3k-1)/2) in terms of the component count k. -/
theorem sharp_threshold :
    Fintype.card Vertex = 9 ∧
    Function.Injective (Sum.elim network.free network.paid) ∧
    PathPartition network.free paths ∧ paths.length = 4 ∧
    network.LPFeasible halfPoint ∧ (∑ e, halfPoint e) = 9/2 ∧
    (∀ x, network.LPFeasible x → 9/2 ≤ ∑ e, x e) ∧
    network.Feasible integralSet ∧ integralSet.card = 6 ∧
    (∀ P, network.Feasible P → 6 ≤ P.card) ∧
    (∑ e, halfPoint e) = (paths.length : ℝ) + 1/2 ∧
    (∀ P, network.Feasible P → (3 * paths.length - 1) / 2 < P.card) := by
  refine ⟨by simp [Vertex],simple,path_forest.1,path_forest.2,
    halfPoint_feasible,halfPoint_sum,fun _ => halfPoint_optimal,
    integralSet_feasible,integralSet_card,fun _ => integralSet_optimal,?_,?_⟩
  · rw [path_forest.2,halfPoint_sum]
    norm_num
  · intro P hp
    rw [path_forest.2]
    exact integralSet_optimal hp

end MAP.ForestThreshold
