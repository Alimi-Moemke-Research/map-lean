/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.SegmentChains
import MAP.Charge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Shared cut labels in a chain

When the difference of two consecutive shores contains another tree,
the mass crossing both shores is at most half the paid degree of their
difference inside the original tree. Otherwise their rows already agree
on all terminal links. Disjointness gives the global mass bound.
-/

@[expose] public section
noncomputable section
namespace MAP.Segment

open Finset MAP.Forest MAP.EvenCuts MAP.TightRows Cslib.Multigraph

variable {V F E : Type} [Fintype V] [DecidableEq V] [Fintype F] [Fintype E]
    {G : Network V F E} {K S T : Finset V} {O : Finset (Finset V)}
    {p : Finset V → V} {x : E → ℝ}

theorem Gap.outside_empty (h : Gap G p O K S T) (ho : Shores G x O) (hp : Anchors G p) :
    edgeCut G.free (outside (K,S,T)) = ∅ := by
  refine eq_empty_of_forall_notMem fun f hf => ?_
  obtain ⟨a,ha,b,hb,he⟩ := mem_edgeCut.mp hf
  obtain ⟨J,hj,ha'⟩ := part_exists G a
  obtain ⟨hw,hk⟩ := mem_sdiff.mp ha
  have hn : J ≠ K := fun hh => hk (hh ▸ ha')
  have hb' := part_closed hj ha' he
  have hns := ho.other hp h.tree h.left hj hn ha' hb'
  have hnt := ho.other hp h.tree h.right hj hn ha' hb'
  apply mem_compl.mp hb
  refine mem_sdiff.mpr ⟨?_,fun h' => hn (part_unique hj h.tree hb' h')⟩
  rw [mem_sdiff,← hns,← hnt]
  exact mem_sdiff.mp hw

variable [DecidableEq E]

def removed (G : Network V F E) (i : Triple V) :=
  if outside i = ∅ then ∅ else
    terminalLinks G ∩ (edgeCut G.paid i.2.1 ∩ edgeCut G.paid i.2.2)

def discarded (G : Network V F E) (p : Finset V → V) (O : Finset (Finset V)) :=
  (gaps G p O).biUnion (removed G)

theorem discarded_subset : discarded G p O ⊆ terminalLinks G := by
  intro e he
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
  unfold removed at hi
  split at hi
  · exact (notMem_empty e hi).elim
  · exact (mem_inter.mp hi).1

omit [Fintype F] in
theorem nested_sum (G : Network V F E) (hst : S ⊆ T) (e : E) :
    row G S e + row G T e = row G (T \ S) e +
      2 * (if e ∈ edgeCut G.paid S ∩ edgeCut G.paid T then 1 else 0) := by
  obtain ⟨a,b,he⟩ : ∃ a b, G.paid e = s(a,b) := by
    obtain ⟨a,b⟩ := G.paid e
    exact ⟨a,b,rfl⟩
  have hx : e ∈ edgeCut G.paid (T \ S) ↔
      (e ∈ edgeCut G.paid S ∧ e ∉ edgeCut G.paid T) ∨
      (e ∈ edgeCut G.paid T ∧ e ∉ edgeCut G.paid S) := by
    have ha : a ∈ S → a ∈ T := fun h => hst h
    have hb : b ∈ S → b ∈ T := fun h => hst h
    simp only [mem_cut_of_eq he,mem_sdiff]
    grind
  simp only [row,hx,mem_inter]
  by_cases hs : e ∈ edgeCut G.paid S <;> by_cases ht : e ∈ edgeCut G.paid T <;>
    norm_num [hs,ht]

theorem Gap.row_cases (h : Gap G p O K S T) :
    (∀ e ∈ terminalLinks G, row G S e = row G T e) ∨
    (∀ e ∈ terminalLinks G, e ∉ discarded G p O →
      row G S e + row G T e = row G (T \ S) e) := by
  by_cases hn : outside (K,S,T) = ∅
  · left
    intro e he
    have hu (v : V) (hv : v ∈ G.paid e) : v ∈ T ↔ v ∈ S := by
      refine ⟨fun ht => ?_,fun hs => (Laminar.child_ssubset h.child).1 hs⟩
      by_contra hs
      have hw : v ∈ T \ S := mem_sdiff.mpr ⟨ht,hs⟩
      have hk : v ∈ K := by
        by_contra hk
        have hmem : v ∈ outside (K,S,T) := mem_sdiff.mpr ⟨hw,hk⟩
        rw [hn] at hmem
        exact notMem_empty _ hmem
      have hh := h.avoids (show v ∈ inside (K,S,T) from mem_inter.mpr ⟨hw,hk⟩)
      exact (mem_sdiff.mp hh).2 ((mem_filter.mp he).2 v hv)
    obtain ⟨a,b,heq⟩ : ∃ a b, G.paid e = s(a,b) := by
      obtain ⟨a,b⟩ := G.paid e
      exact ⟨a,b,rfl⟩
    have ha := hu a (by rw [heq]; exact Sym2.mem_mk_left ..)
    have hb := hu b (by rw [heq]; exact Sym2.mem_mk_right ..)
    simp only [row,mem_cut_of_eq heq,ha,hb]
  · right
    intro e he hn'
    have hh : e ∉ edgeCut G.paid S ∩ edgeCut G.paid T := by
      intro hm
      apply hn'
      refine mem_biUnion.mpr ⟨(K,S,T),mem_gaps.mpr h,?_⟩
      rw [removed,ite_eq_right hn]
      exact mem_inter.mpr ⟨he,hm⟩
    rw [nested_sum G (Laminar.child_ssubset h.child).1,ite_eq_right hh,mul_zero,add_zero]

omit [Fintype F] in
private theorem nested_mass (G : Network V F E) (hst : S ⊆ T) (x : E → ℝ) :
    (∑ e ∈ edgeCut G.paid S, x e) + (∑ e ∈ edgeCut G.paid T, x e) =
      (∑ e ∈ edgeCut G.paid (T \ S), x e) +
      2 * ∑ e ∈ edgeCut G.paid S ∩ edgeCut G.paid T, x e := by
  rw [← row_sum G,← row_sum G,← row_sum G,← sum_add_distrib]
  have hw (e : E) : row G S e * x e + row G T e * x e =
      row G (T \ S) e * x e +
        2 * (if e ∈ edgeCut G.paid S ∩ edgeCut G.paid T then x e else 0) := by
    rw [← add_mul,nested_sum G hst,add_mul,mul_assoc]
    split <;> simp
  simp_rw [hw]
  rw [sum_add_distrib,← mul_sum,sum_ite_mem,univ_inter]

theorem Gap.removed_mass (h : Gap G p O K S T) (ho : Shores G x O)
    (hp : Anchors G p) (hx : G.LPFeasible x) :
    2 * (∑ e ∈ removed G (K,S,T), x e) ≤
      ∑ v ∈ inside (K,S,T), ∑ e ∈ edgeCut G.paid {v}, x e := by
  have hx' := fun e => (hx.1 e).1
  apply le_trans _ (Flexibility.cut_le_singletons G.paid x hx' (inside (K,S,T)))
  by_cases hn : outside (K,S,T) = ∅
  · rw [removed,ite_eq_left hn,sum_empty,mul_zero]
    exact sum_nonneg fun e _ => hx' e
  have hb : (∑ e ∈ removed G (K,S,T), x e) ≤
      ∑ e ∈ edgeCut G.paid S ∩ edgeCut G.paid T, x e := by
    rw [removed,ite_eq_right hn]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun e _ _ => hx' e)
  have hc := hx.2 (outside (K,S,T)) ⟨ne_empty_iff_nonempty.mp hn,by
    intro he
    have hh : p K ∈ outside (K,S,T) := he.symm ▸ mem_univ _
    exact (mem_sdiff.mp hh).2 (mem_ends.mp (hp _ h.tree)).1⟩
  rw [h.outside_empty ho hp,card_empty,Nat.cast_zero,zero_add] at hc
  have he : outside (K,S,T) = BridgeRank.xorShore (T \ S) (inside (K,S,T)) := by
    ext v
    simp only [outside,inside,BridgeRank.xorShore,mem_sdiff,mem_union,mem_inter]
    grind
  have hw : (∑ e ∈ edgeCut G.paid (outside (K,S,T)), x e) ≤
      (∑ e ∈ edgeCut G.paid (T \ S), x e) +
      (∑ e ∈ edgeCut G.paid (inside (K,S,T)), x e) := by
    rw [← row_sum G,← row_sum G,← row_sum G,he,← sum_add_distrib]
    refine sum_le_sum fun e _ => ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (BridgeRank.row_xor_bound _ _ _ _) (hx' e)
  have hm := nested_mass G (Laminar.child_ssubset h.child).1 x
  have hs := (ho.tight _ (mem_slice.mp h.left).1).2
  have ht := (ho.tight _ (mem_slice.mp h.right).1).2
  rw [capacity,(ho.cross hp h.tree h.left).1] at hs
  rw [capacity,(ho.cross hp h.tree h.right).1] at ht
  norm_num at hs ht
  linarith only [hb,hc,hw,hm,hs,ht]

theorem discarded_mass (ho : Shores G x O) (hp : Anchors G p) (hx : G.LPFeasible x) :
    (∑ e ∈ discarded G p O, x e) ≤ internalMass G x / 2 := by
  have h (A : Finset (Triple V)) :
      (∑ e ∈ A.biUnion (removed G), x e) ≤ ∑ i ∈ A, ∑ e ∈ removed G i, x e := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert i A hi ih =>
      rw [biUnion_insert,sum_insert hi]
      have hn : 0 ≤ ∑ e ∈ removed G i ∩ A.biUnion (removed G), x e :=
        sum_nonneg fun e _ => (hx.1 e).1
      have hu := sum_union_inter (s₁ := removed G i) (s₂ := A.biUnion (removed G)) (f := x)
      linarith only [hn,hu,ih]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2),mul_comm]
  apply (mul_le_mul_of_nonneg_left (h _) (by norm_num : (0 : ℝ) ≤ 2)).trans
  let f (v : V) := ∑ e ∈ edgeCut G.paid {v}, x e
  rw [mul_sum]
  have hh : (gaps G p O).biUnion inside ⊆ univ \ terminals G := by
    intro v hv
    obtain ⟨⟨K,S,T⟩,hi,hu⟩ := mem_biUnion.mp hv
    exact (mem_gaps.mp hi).avoids hu
  calc
    _ ≤ ∑ i ∈ gaps G p O, ∑ v ∈ inside i, f v := by
      apply sum_le_sum
      rintro ⟨K,S,T⟩ hi
      exact (mem_gaps.mp hi).removed_mass ho hp hx
    _ = ∑ v ∈ (gaps G p O).biUnion inside, f v := (sum_biUnion (inside_disjoint ho p)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hh (fun v _ _ =>
      sum_nonneg fun e _ => (hx.1 e).1)

end MAP.Segment
