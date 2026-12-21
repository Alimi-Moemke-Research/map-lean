/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentGraphShore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Paid labels and their weights
-/

@[expose] public section
namespace MAP.Attachment.Graph

open Expanded Finset Cslib.Multigraph

variable {k : ℕ} {s : ℕ → Choice}

noncomputable def pack (f g : ℕ → ℝ) (v : Fin 3 → ℝ) (x : ℕ → Table) : Paid k s → ℝ
  | .inl i => f i
  | .inr (.inl i) => g i
  | .inr (.inr (r,c)) => weights v x r.1 r.2 c

theorem unpack (y : Paid k s → ℝ) :
    ∃ f g v x, y = pack f g v x ∧ g k = 0 := by
  let f (i : ℕ) := if h : i < k+1 then y (.inl ⟨i,h⟩) else 0
  let g (i : ℕ) := if h : i < k then y (.inr (.inl ⟨i,h⟩)) else 0
  let x (j : ℕ) (t c : Fin 3) := if h : j < k then
    if ht : (choice s j).present t then y (.inr (.inr (⟨⟨j,h⟩,⟨t,ht⟩⟩,c))) else 0 else 0
  refine ⟨f,g,x 0 0,x,?_,by simp [g]⟩
  funext e
  rcases e with i | i | ⟨⟨j,t⟩,c⟩
  · simp only [pack,f,dite_eq_left i.isLt]
  · simp [pack,g,i.isLt]
  · have he : weights (x 0 0) x j t c = x j t c := by
      by_cases h : j.val = 0
      · have ht := t.property
        have h0 : t.val = 0 := by simpa [choice,h,Choice.present,Choice.drop] using ht
        simp [weights,h,h0]
      · simp [weights,h]
    rw [pack,he]
    simp [x,j.isLt,t.property]

theorem sum_tri (b : Tri k s → Fin 3 → ℝ) (d : ℕ → Fin 3 → Fin 3 → ℝ)
    (h : ∀ r c, b r c = d r.1 r.2 c) :
    (∑ e : Tri k s × Fin 3, b e.1 e.2) =
    ∑ j ∈ range k, ∑ t : Fin 3, if (choice s j).present t then ∑ c, d j t c else 0 := by
  rw [Fintype.sum_prod_type,Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp only [h]
  rw [← sum_filter]
  symm
  exact sum_subtype _ (fun t => by simp) (fun t => ∑ c, d i t c)

variable (f g : ℕ → ℝ) (v : Fin 3 → ℝ) (x : ℕ → Table)

theorem pack_cost (hk : 2 ≤ k) (hg : g k = 0) :
    (∑ e : Paid k s, pack f g v x e) = total k s f g v x := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  have ht := sum_tri (k := k) (s := s)
    (fun r c => pack f g v x (.inr (.inr (r,c)))) (weights v x) (fun _ _ => rfl)
  rw [ht]
  have he (j : ℕ) : (∑ t : Fin 3, if (choice s j).present t then
      ∑ c, weights v x j t c else 0) =
      if j=0 then (∑ c, v c) else siteCost (s j) (x j) := by
    by_cases h : j = 0
    · simp [h,choice,Choice.present,Choice.drop,weights]
    · simp [h,choice,weights,siteCost]
  simp only [he,pack]
  have hf : (∑ i : Fin (k+1), f i) = ∑ i ∈ range (k+1), f i := Fin.sum_univ_eq_sum_range f _
  have hx : (∑ i : Fin k, g i) = ∑ i ∈ range k, g i := Fin.sum_univ_eq_sum_range g _
  rw [hf,hx]
  conv_lhs => rhs; rhs; rw [← add_sum_erase _ _ (mem_range.mpr (by omega : 0 < k))]
  have hh : (∑ j ∈ (range k).erase 0, if j=0 then (∑ c, v c) else siteCost (s j) (x j)) =
      ∑ j ∈ sites k, siteCost (s j) (x j) := by
    exact sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1
  rw [hh,total,MAP.Lower.caterpillarCost,sum_add_distrib,sum_range_succ g,hg]
  simp [add_assoc]


theorem pack_cut (U : Leaves) (T : Colors) :
    (∑ e ∈ edgeCut (paid (k := k) (s := s)) (shore k s U T), pack f g v x e) =
    (∑ i ∈ range (k+1), Expanded.val (f i) (U i) (U (i+1))) +
    ((∑ i ∈ range k, Expanded.val (g i) (U i) (target k s U T i)) +
      ∑ j ∈ range k, inside (choice s j) (weights v x j) (T j)) := by
  let C := contribution (paid (k := k) (s := s)) (pack f g v x) U T
  have hf (i : Fin (k+1)) : C (.inl i) = Expanded.val (f i) (U i) (U (i.val+1)) := by
    exact crossing _ _ _ _ _ (paid.eq_1 i)
  have hg (i : Fin k) : C (.inr (.inl i)) =
      Expanded.val (g i) (U i) (target k s U T i) := by
    unfold C
    rw [crossing _ _ _ _ _ (paid.eq_2 i),receive,target]
    split <;> rfl
  have ht := sum_tri (k := k) (s := s)
    (fun r c => C (.inr (.inr (r,c))))
    (fun j t c => Expanded.val (weights v x j t c) (T j t (c+1)) (T j t (c+2)))
    (by intro r c; exact crossing _ _ _ _ _ (paid.eq_3 r c))
  rw [crossing_sum,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change (∑ i, C (.inl i)) + ((∑ i, C (.inr (.inl i))) + ∑ e, C (.inr (.inr e))) = _
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,ht]
  simp only [hf,hg,inside]

end MAP.Attachment.Graph
