/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedRecursion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Weighted rounding of a supplied half-integral solution

Move the unit labels into the mandatory graph, remove zero coordinates,
and transfer each solution back to the original network with the unit
labels purchased. The only distributional assumption is on split-free
networks no larger than the input.
-/

@[expose] public section
namespace MAP.Weighted
open Finset Cslib.Multigraph MAP.Half

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] (G : Network V F E) (x : E → ℝ)

noncomputable def normalized : Network V (F ⊕ ↥(ones x)) ↥(halves x) where
  free := Sum.elim G.free (fun e => G.paid e.val)
  paid e := G.paid e.val
  free_loopless
    | .inl f => G.free_loopless f
    | .inr e => G.paid_loopless e.val
  paid_loopless e := G.paid_loopless e.val

def incl (P : Finset E) : ↥P ↪ E := ⟨Subtype.val,Subtype.val_injective⟩

omit [Fintype F] in
private theorem cut_incl (P : Finset E) (S : Finset V) :
    (edgeCut (fun e : ↥P => G.paid e.val) S).map (incl P) = edgeCut G.paid S ∩ P := by
  ext e
  rw [mem_map,mem_inter]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨by rw [mem_edgeCut] at hi ⊢; exact hi,i.property⟩
  · rintro ⟨he,hp⟩
    exact ⟨⟨e,hp⟩,by simpa only [mem_edgeCut] using he,rfl⟩

theorem normalized_free (S : Finset V) :
    (edgeCut (normalized G x).free S).card =
      (edgeCut G.free S).card + (edgeCut G.paid S ∩ ones x).card := by
  have he : edgeCut (normalized G x).free S =
      (edgeCut G.free S).disjSum (edgeCut (fun e : ↥(ones x) => G.paid e.val) S) := by
    ext e
    cases e <;> simp [mem_edgeCut,normalized]
  rw [he,card_disjSum,← cut_incl,card_map]

omit [Fintype F] in
theorem normalized_paid (S : Finset V) :
    (edgeCut (normalized G x).paid S).card = (edgeCut G.paid S ∩ halves x).card := by
  rw [← cut_incl,card_map]
  rfl

omit [DecidableEq V] in
theorem normalized_size : size (normalized G x) ≤ size G := by
  have hd : Disjoint (ones x) (halves x) := by
    refine disjoint_left.mpr fun e h h' => ?_
    rw [mem_halves,(mem_ones x).mp h] at h'
    norm_num at h'
  have hc := card_le_univ (ones x ∪ halves x)
  rw [card_union_of_disjoint hd] at hc
  simp only [size,Fintype.card_sum,Fintype.card_coe]
  omega

theorem normalized_safe (hx : G.LPFeasible x) (hh : HalfIntegral x) :
    HalfSafe (normalized G x) := by
  intro S hs
  rw [normalized_free,normalized_paid]
  have hw (e : E) : weight (F := F) x (.inr e) =
      (if e ∈ ones x then 2 else 0) + (if e ∈ halves x then 1 else 0) := by
    rcases hh e with h | h | h <;> norm_num [weight,h]
  have h := safe G x hx hh S hs
  rw [cap_ends] at h
  simp only [weight_free,hw,sum_add_distrib,← sum_filter,filter_mem_eq_inter,
    sum_const,smul_eq_mul] at h
  omega

noncomputable def decoded (P : Finset ↥(halves x)) : Finset E :=
  ones x ∪ P.map (incl (halves x))

omit [DecidableEq E] in
private theorem decoded_disjoint (P : Finset ↥(halves x)) :
    Disjoint (ones x) (P.map (incl (halves x))) := by
  apply disjoint_left.mpr
  intro e he hm
  obtain ⟨i,_,rfl⟩ := mem_map.mp hm
  have h := (mem_halves x).mp i.property
  change i.val ∈ ones x at he
  rw [(mem_ones x).mp he] at h
  norm_num at h

theorem decoded_feasible {P : Finset ↥(halves x)} (hp : (normalized G x).Feasible P) :
    G.Feasible (decoded x P) := by
  intro S hs
  have h := hp S hs
  have hsub : P.map (incl (halves x)) ⊆ halves x := by
    intro e he
    obtain ⟨i,_,rfl⟩ := mem_map.mp he
    exact i.property
  have he : (edgeCut (normalized G x).paid S ∩ P).card =
      (edgeCut G.paid S ∩ P.map (incl (halves x))).card := by
    rw [← card_map (incl (halves x)),map_inter]
    simp only [normalized,cut_incl,inter_assoc,inter_eq_right.mpr hsub]
  have hd := Disjoint.mono (inter_subset_right (s₁ := edgeCut G.paid S))
    (inter_subset_right (s₁ := edgeCut G.paid S)) (decoded_disjoint x P)
  rw [normalized_free,he] at h
  rw [decoded,inter_union_distrib_left,card_union_of_disjoint hd,← add_assoc]
  exact h

omit [DecidableEq E] in
theorem half_cost (hh : HalfIntegral x) (c : E → ℝ) :
    (∑ e, c e * x e) = (∑ e ∈ ones x, c e) + (∑ e : ↥(halves x), c e.val) / 2 := by
  rw [← sum_subtype (halves x) (fun _ => Iff.rfl) c]
  unfold ones halves
  rw [sum_filter,sum_filter,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  rcases hh e with h | h | h <;> norm_num [h]

/-- From a leaf distribution with the prescribed marginals one obtains
the ratio on the original labels of any half-integral feasible input. -/
theorem LeafBound.weighted_half {B : ℕ} (hbase : LeafBound (13 / 16) (size G) B)
    (hx : G.LPFeasible x) (hh : HalfIntegral x) (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∃ Q : Finset E, G.Feasible Q ∧ (∑ e ∈ Q, c e) ≤ 13 / 8 * ∑ e, c e * x e := by
  have hu : 0 ≤ ∑ e ∈ ones x, c e := sum_nonneg (fun e _ => hc e)
  obtain ⟨P,hp,hbound⟩ := hbase.round (normalized_size G x)
    (normalized_safe G x hx hh) (fun e => c e.val) hu
  refine ⟨decoded x P,decoded_feasible G x hp,?_⟩
  rw [half_cost x hh,decoded,sum_union (decoded_disjoint x P),sum_map]
  exact hbound

end MAP.Weighted
