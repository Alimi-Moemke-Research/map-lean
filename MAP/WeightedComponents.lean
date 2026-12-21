/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BridgeComponents
public import MAP.WeightedContraction
public import Mathlib.LinearAlgebra.Dimension.Finrank
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Connectivity inequalities for the half-marginal distribution

For a set B of deleted half-links let r(B) count the components that
remain, less one. Work before contracting the mandatory components,
which leaves the count unchanged. Functions constant along retained
edges form a space of dimension equal to the component count. The
dimension formula proves supermodularity. Summing the component cuts
shows that the all-half vector meets the resulting inequalities.
-/

@[expose] public section
noncomputable section
namespace MAP.Weighted

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.BridgeRank

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : Network V F E)

namespace Components

/-- A function constant on each retained edge is constant on components. -/
def space (J : Finset E) : Submodule ℝ (V → ℝ) where
  carrier := {f | ∀ u v, (∃ i, G.free i = s(u,v)) ∨ (∃ e ∈ J, G.paid e = s(u,v)) →
    f u = f v}
  zero_mem' := fun _ _ _ => rfl
  add_mem' := fun hf hg u v h => congrArg₂ (· + ·) (hf u v h) (hg u v h)
  smul_mem' := fun a _ hf u v h => congrArg (a • ·) (hf u v h)

theorem part_eq_of_edge (J : Finset E) (u v : V)
    (h : (∃ i, G.free i = s(u,v)) ∨ (∃ e ∈ J, G.paid e = s(u,v))) :
    part G J u = part G J v := by
  by_contra hn
  let S := shore G J (part G J u)
  have hu : u ∈ S := (in_shore _ _ _ _).mpr rfl
  have hv : v ∉ S := fun h' => hn ((in_shore _ _ _ _).mp h').symm
  have hz : fixed G J S = ∅ := fixed_shore _ _ _
  rcases h with ⟨i,hi⟩|⟨e,he,he'⟩
  · have hm : Sum.inl i ∈ fixed G J S :=
      inl_mem_disjSum.mpr ((EvenCuts.mem_cut_of_eq hi).mpr (.inl ⟨hu,hv⟩))
    simp [hz] at hm
  · have hm : Sum.inr e ∈ fixed G J S := inr_mem_disjSum.mpr
      (mem_inter.mpr ⟨(EvenCuts.mem_cut_of_eq he').mpr (.inl ⟨hu,hv⟩),he⟩)
    simp [hz] at hm

theorem eq_on_part (J : Finset E) {f : V → ℝ} (hf : f ∈ space G J) {u v : V}
    (h : part G J u = part G J v) : f u = f v := by
  let S := univ.filter (fun w => f w = f u)
  have hs : fixed G J S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hh : ∃ a ∈ S, ∃ b ∉ S, f a = f b := by
      cases i with
      | inl i =>
        obtain ⟨a,ha,b,hb,he⟩ := mem_edgeCut.mp (inl_mem_disjSum.mp hi)
        exact ⟨a,ha,b,mem_compl.mp hb,hf a b (.inl ⟨i,he⟩)⟩
      | inr e =>
        obtain ⟨hc,he⟩ := mem_inter.mp (inr_mem_disjSum.mp hi)
        obtain ⟨a,ha,b,hb,he'⟩ := mem_edgeCut.mp hc
        exact ⟨a,ha,b,mem_compl.mp hb,hf a b (.inr ⟨e,he,he'⟩)⟩
    obtain ⟨a,ha,b,hb,hab⟩ := hh
    exact hb (mem_filter.mpr ⟨mem_univ _,hab.symm.trans (mem_filter.mp ha).2⟩)
  have hv := part_respects G J S hs u v h (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  exact (mem_filter.mp hv).2.symm

/-- Pulling a function back from the set of components identifies the
coordinate space on those components with the edge-constant functions. -/
theorem finrank_space (J : Finset E) :
    Module.finrank ℝ (space G J) = (components G J).card := by
  let p : (↥(components G J) → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f v => f (part G J v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective p := by
    intro f g h
    funext c
    obtain ⟨v,rfl⟩ := part_onto G J c
    exact congrFun h v
  have he : space G J = LinearMap.range p := by
    ext f
    constructor
    · intro hf
      refine ⟨fun c => f (Function.surjInv (part_onto G J) c),?_⟩
      funext v
      exact eq_on_part G J hf (Function.surjInv_eq (part_onto G J) (part G J v))
    · rintro ⟨g,rfl⟩ u v h
      exact congrArg g (part_eq_of_edge G J u v h)
  rw [he,LinearMap.finrank_range_of_inj hi,Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

omit [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E] in
theorem space_antitone {A B : Finset E} (h : A ⊆ B) : space G B ≤ space G A := by
  intro f hf u v h'
  apply hf u v
  exact h'.imp_right fun ⟨e,he,he'⟩ => ⟨e,h he,he'⟩

omit [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] in
theorem space_union (A B : Finset E) : space G (A ∪ B) = space G A ⊓ space G B := by
  refine le_antisymm (le_inf (space_antitone G subset_union_left)
    (space_antitone G subset_union_right)) ?_
  rintro f ⟨ha,hb⟩ u v (h|⟨e,he,he'⟩)
  · exact ha u v (.inl h)
  rcases mem_union.mp he with h|h
  · exact ha u v (.inr ⟨e,h,he'⟩)
  · exact hb u v (.inr ⟨e,h,he'⟩)

theorem count_supermodular (A B : Finset E) :
    (components G A).card + (components G B).card ≤
      (components G (A ∩ B)).card + (components G (A ∪ B)).card := by
  have hle : space G A ⊔ space G B ≤ space G (A ∩ B) :=
    sup_le (space_antitone G inter_subset_left) (space_antitone G inter_subset_right)
  simp only [← finrank_space]
  rw [space_union,← Submodule.finrank_sup_add_finrank_inf_eq]
  exact Nat.add_le_add_right (Submodule.finrank_mono hle) _

end Components

/-- The extra components created by deleting the labels in B. -/
def componentRank (B : Finset E) : ℕ := (components G Bᶜ).card - 1

theorem componentRank_supermodular (S T : Finset E) :
    componentRank G S + componentRank G T ≤
      componentRank G (S ∩ T) + componentRank G (S ∪ T) := by
  have hm := Components.count_supermodular G Sᶜ Tᶜ
  simp only [componentRank,compl_inter,compl_union]
  by_cases h : Nonempty V
  · obtain ⟨v⟩ := h
    have hp (A : Finset E) : 0 < (components G A).card :=
      card_pos.mpr ⟨_,(part G A v).property⟩
    have hS := hp Sᶜ
    have hT := hp Tᶜ
    omega
  · have he (A : Finset E) : (components G A).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨v,_⟩ := part_onto G A ⟨c,hc⟩
      exact h ⟨v⟩
    simp [he]

/-- If deletion leaves two or more components, each has at least four
outgoing half-links, all of which are among the deleted labels. -/
theorem component_count_bound (hG : HalfSafe G) (B : Finset E)
    (hc : 2 ≤ (components G Bᶜ).card) :
    4 * (components G Bᶜ).card ≤ 2 * B.card := by
  have hshore (c : ↥(components G Bᶜ)) :
      (4 : ℝ) ≤ ∑ e ∈ B, TightRows.row G (shore G Bᶜ c) e := by
    let S := shore G Bᶜ c
    have hz : fixed G Bᶜ S = ∅ := fixed_shore _ _ _
    rw [fixed,disjSum_eq_empty] at hz
    have ht : 4 ≤ 2 * (edgeCut G.free S).card + (edgeCut G.paid S).card :=
      hG _ (shore_nontrivial G Bᶜ hc c)
    have hsub : edgeCut G.paid S ⊆ B := by
      intro e he
      by_contra hn
      have h' := mem_inter.mpr ⟨he,mem_compl.mpr hn⟩
      rw [hz.2] at h'
      exact notMem_empty _ h'
    rw [hz.1,card_empty,mul_zero,zero_add] at ht
    change (4 : ℝ) ≤ ∑ e ∈ B, TightRows.row G S e
    simp only [TightRows.row,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hsub]
    exact_mod_cast ht
  have hs := sum_le_sum (s := univ) (fun c _ => hshore c)
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_comm _ (4 : ℝ),sum_comm] at hs
  have ht := hs.trans (sum_le_sum (s := B) (fun e _ => sum_shore_le G Bᶜ e))
  rw [sum_const,nsmul_eq_mul,mul_comm _ (2 : ℝ)] at ht
  exact_mod_cast ht

theorem componentRank_half (hG : HalfSafe G) (B : Finset E) :
    2 * componentRank G B ≤ B.card := by
  unfold componentRank
  by_cases hc : 2 ≤ (components G Bᶜ).card
  · have := component_count_bound G hG B hc
    omega
  omega

/-- It suffices to check the rank inequality for the complement of the
selected set. It rules out two vertices separated by an empty cut. -/
theorem connected_of_componentRank (T : Finset E)
    (hT : ∀ B, componentRank G B ≤ (B ∩ T).card) :
    ∀ S, IsNonTrivialCut S → 1 ≤ cutCount G T S := by
  have hc : (components G T).card ≤ 1 := by
    have h := hT Tᶜ
    have hz : Tᶜ ∩ T = ∅ := by ext e; simp
    rw [componentRank,compl_compl,hz,card_empty] at h
    omega
  intro S hs
  by_contra hn
  have hz : fixed G T S = ∅ := by
    apply card_eq_zero.mp
    rw [fixed,card_disjSum]
    unfold cutCount at hn
    omega
  obtain ⟨u,hu⟩ := hs.1
  apply hs.2
  apply eq_univ_of_forall
  intro v
  have he : part G T u = part G T v :=
    Subtype.ext (card_le_one.mp hc _ (part G T u).property _ (part G T v).property)
  exact part_respects G T S hz u v he hu

/-- The supermodular lower bounds for the connected first-stage sets. -/
theorem exists_rank (hG : HalfSafe G) :
    ∃ r : Finset E → ℕ, (∀ S T, r S + r T ≤ r (S ∩ T) + r (S ∪ T)) ∧
      (∀ S, 2 * r S ≤ S.card) ∧ (∀ T : Finset E, (∀ A, r A ≤ (A ∩ T).card) →
        ∀ S, IsNonTrivialCut S → 1 ≤ cutCount G T S) :=
  ⟨componentRank G,componentRank_supermodular G,componentRank_half G hG,
    connected_of_componentRank G⟩

end MAP.Weighted
