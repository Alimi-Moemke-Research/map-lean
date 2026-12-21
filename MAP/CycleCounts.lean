/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleContract
public import MAP.CycleJoinCore
import MAP.ForestPaths
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Counting blocks and surviving mass after simultaneous contraction

Each contracted set consists of whole matching pairs. Its new vertex
replaces half as many blocks as the set has vertices, and no surviving
matching edge can touch a contracted vertex. All purchased internal
labels disappear before the residual ear construction.
-/

@[expose] public section
noncomputable section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph MAP.Contraction

variable {V F E C : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq C] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (S : Finset C) (D : C → Finset V)

omit [Fintype F] [Fintype V] [Fintype E] [DecidableEq C] [DecidableEq F] [DecidableEq E] in
private theorem label_internal {I : Type} (g : I → Sym2 V)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    {i : C} (hi : i ∈ S) {e : I} (he : ∀ v ∈ g e, v ∈ D i) :
    ((g e).map (collapse S D)).IsDiag := by
  obtain ⟨u,v,huv⟩ : ∃ u v, g e = s(u,v) := by
    obtain ⟨u,v⟩ := g e
    exact ⟨u,v,rfl⟩
  rw [huv] at he ⊢
  rw [Sym2.map_mk,Sym2.mk_isDiag_iff]
  exact (collapse_mem S D hd hi (he u (Sym2.mem_mk_left ..))).trans
    (collapse_mem S D hd hi (he v (Sym2.mem_mk_right ..))).symm

omit [Fintype E] [DecidableEq E] in
private theorem internal_free_eq
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j)) :
    univ.filter (fun f => ((G.free f).map (collapse S D)).IsDiag) =
      S.biUnion (fun i => Forest.edges G (D i)) := by
  ext f
  simp only [mem_filter,mem_univ,true_and,mem_biUnion,Forest.mem_edges]
  refine ⟨?_,fun ⟨i,hi,he⟩ => label_internal S D G.free hd hi he⟩
  intro h
  obtain ⟨u,v,hf⟩ : ∃ u v, G.free f = s(u,v) := by
    obtain ⟨u,v⟩ := G.free f
    exact ⟨u,v,rfl⟩
  rw [hf,Sym2.map_mk,Sym2.mk_isDiag_iff] at h
  cases hu : collapse S D u with
  | inl i =>
    have hv := collapse_inl S D (h.symm.trans hu)
    refine ⟨i.val,i.property,?_⟩
    rw [hf]
    simp [Sym2.mem_iff,collapse_inl S D hu,hv]
  | inr w =>
    have he := (collapse_inr S D hu).trans (collapse_inr S D (h.symm.trans hu)).symm
    have := G.free_loopless f
    simp [hf,Sym2.mk_isDiag_iff,he] at this

omit [Fintype E] [DecidableEq E] in
private theorem live_free_count
    (hp : ∀ v, (incidence G.free v).card = 1)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (hfree : ∀ i ∈ S, edgeCut G.free (D i) = ∅) :
    Fintype.card (Live G.free (collapse S D)) =
      Fintype.card F - ∑ i ∈ S, (D i).card / 2 := by
  have he : (↑S : Set C).PairwiseDisjoint (fun i => Forest.edges G (D i)) := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro f hi' hj'
    obtain ⟨v,hv⟩ : ∃ v, v ∈ G.free f := by
      obtain ⟨u,v⟩ := G.free f
      exact ⟨u,Sym2.mem_mk_left ..⟩
    exact disjoint_left.mp (hd i hi j hj hij) (Forest.mem_edges.mp hi' v hv)
      (Forest.mem_edges.mp hj' v hv)
  unfold Live
  rw [Fintype.card_subtype_compl,Fintype.card_subtype,internal_free_eq G S D hd,
    card_biUnion he]
  congr 1
  apply sum_congr rfl
  intro i hi
  have h := Forest.degree_sum G (D i)
  simp only [Forest.degree,hp,hfree i hi,card_empty,sum_const,smul_eq_mul,mul_one] at h
  omega

omit [Fintype E] [DecidableEq E] in
private theorem blocks_add
    (hp : ∀ v, (incidence G.free v).card = 1)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (hn : ∀ i ∈ S, (D i).Nonempty)
    (hfree : ∀ i ∈ S, edgeCut G.free (D i) = ∅) :
    Fintype.card (Collapsed S D) + (∑ i ∈ S, ((D i).card / 2 - 1)) =
      Fintype.card F + Fintype.card (Live G.free (collapse S D)) := by
  have hd' : (↑S : Set C).PairwiseDisjoint D := fun i hi j hj hij => hd i hi j hj hij
  have hc (i : C) (hi : i ∈ S) : (D i).card = 2 * ((D i).card / 2) := by
    have h := Forest.degree_sum G (D i)
    simp only [Forest.degree,hp,hfree i hi,card_empty,sum_const,smul_eq_mul,mul_one] at h
    omega
  have hn' (i : C) (hi : i ∈ S) : 1 ≤ (D i).card / 2 := by
    have := hc i hi
    have := card_pos.mpr (hn i hi)
    omega
  have hsum : (S.biUnion D).card = 2 * ∑ i ∈ S, (D i).card / 2 := by
    rw [card_biUnion hd',mul_sum]
    exact sum_congr rfl hc
  have hnum := sum_le_sum hn'
  simp only [sum_const,smul_eq_mul,mul_one] at hnum
  have hle := card_le_univ (S.biUnion D)
  rw [live_free_count G S D hp hd hfree]
  unfold Collapsed
  rw [Fintype.card_sum,Fintype.card_coe,
    Fintype.card_subtype_compl,Fintype.card_coe,sum_tsub_distrib S hn',sum_const,
    smul_eq_mul,mul_one]
  have := perfect_card G hp
  omega

omit [Fintype E] [DecidableEq E] in
/-- Each component on k free pairs accounts for a drop of k−1 blocks. -/
theorem collapsed_blocks
    (hp : ∀ v, (incidence G.free v).card = 1)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (hn : ∀ i ∈ S, (D i).Nonempty)
    (hfree : ∀ i ∈ S, edgeCut G.free (D i) = ∅) :
    Fintype.card (Collapsed S D) - Fintype.card (Live G.free (collapse S D)) =
      Fintype.card F - ∑ i ∈ S, ((D i).card / 2 - 1) := by
  have := blocks_add G S D hp hd hn hfree
  omega

omit [Fintype E] [DecidableEq E] in
/-- The block identity in the real-valued budget. -/
theorem collapsed_blocks_real
    (hp : ∀ v, (incidence G.free v).card = 1)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (hn : ∀ i ∈ S, (D i).Nonempty)
    (hfree : ∀ i ∈ S, edgeCut G.free (D i) = ∅) :
    (Fintype.card (Collapsed S D) : ℝ) - Fintype.card (Live G.free (collapse S D)) =
      (Fintype.card F : ℝ) - ∑ i ∈ S, (((D i).card : ℝ) / 2 - 1) := by
  have hb := congrArg (Nat.cast : ℕ → ℝ) (blocks_add G S D hp hd hn hfree)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sum] at hb
  have he : ∑ i ∈ S, (((D i).card / 2 - 1 : ℕ) : ℝ) =
      ∑ i ∈ S, (((D i).card : ℝ) / 2 - 1) := by
    refine sum_congr rfl ?_
    intro i hi
    have h := Forest.degree_sum G (D i)
    simp only [Forest.degree,hp,hfree i hi,card_empty,sum_const,smul_eq_mul,mul_one] at h
    have := card_pos.mpr (hn i hi)
    have h2 : (D i).card = 2 * ((D i).card / 2) := by omega
    have hr : ((D i).card : ℝ) = 2 * (((D i).card / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith only [hr]
  rw [he] at hb
  linarith only [hb]

omit [Fintype F] [Fintype V] [DecidableEq F] in
/-- The residual paid mass omits every label purchased in a contracted set. -/
theorem collapsed_mass (P : C → Finset E) (z : E → ℝ)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (hP : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (P i) (P j))
    (hinside : ∀ i ∈ S, ∀ e ∈ P i, ∀ v ∈ G.paid e, v ∈ D i)
    (hz : ∀ e, 0 ≤ z e) :
    (∑ e : Live G.paid (collapse S D), z e.val) ≤
      (∑ e, z e) - ∑ i ∈ S, ∑ e ∈ P i, z e := by
  let R := univ.filter (fun e => ((G.paid e).map (collapse S D)).IsDiag)
  have hsub : S.biUnion P ⊆ R := by
    intro e he
    obtain ⟨i,hi,hie⟩ := mem_biUnion.mp he
    exact mem_filter.mpr ⟨mem_univ _,label_internal S D G.paid hd hi (hinside i hi e hie)⟩
  have hP' : (↑S : Set C).PairwiseDisjoint P := fun i hi j hj hij => hP i hi j hj hij
  have hle := sum_le_sum_of_subset_of_nonneg (f := z) hsub (fun e _ _ => hz e)
  rw [sum_biUnion hP',sum_subtype R (p := fun e => ((G.paid e).map (collapse S D)).IsDiag)
    (by intro e; simp [R])] at hle
  rw [← sum_project_add_internal G.paid (collapse S D) z]
  exact le_sub_iff_add_le.mpr (add_le_add_right hle _)

omit [DecidableEq C] [Fintype E] [DecidableEq F] [DecidableEq E] in
/-- Every surviving matching endpoint has a singleton fibre. -/
theorem live_singleton
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (hfree : ∀ i ∈ S, edgeCut G.free (D i) = ∅) :
    ∀ f : Live G.free (collapse S D), ∀ v ∈ G.free f.val, ∀ u,
      collapse S D u = collapse S D v → u = v := by
  intro f v hv u hu
  by_cases hn : v ∈ S.biUnion D
  · obtain ⟨i,hi,hiv⟩ := mem_biUnion.mp hn
    obtain ⟨w,hw⟩ := Sym2.mem_iff_exists.mp hv
    have hiw : w ∈ D i := by
      by_contra hb
      have hh := (EvenCuts.mem_cut_of_eq hw).mpr (.inl ⟨hiv,hb⟩)
      simp [hfree i hi] at hh
    apply False.elim
    apply f.property
    rw [hw,Sym2.map_mk,Sym2.mk_isDiag_iff,collapse_mem S D hd hi hiv,
      collapse_mem S D hd hi hiw]
  exact collapse_inr S D (hu.trans (collapse_out S D hn))

end MAP.CycleJoin
