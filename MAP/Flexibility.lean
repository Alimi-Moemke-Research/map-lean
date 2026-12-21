/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Expose
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Iterating the flexibility step of Lemma 4.2

An index in I denotes an available genuine pair. The graph G S is the
endpoint graph when just the indices in S have been made flexible.
All matching arguments use a fixed vertex type. The two remaining
interfaces are the realization of a new adjacency by one flag and
a lower bound on the charge of a confined family. The construction
and the trace do not use the weights.
-/

@[expose] public section
namespace MAP.Flexibility

open Finset MAP.Separator MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    {M : Finset (Sym2 V)} {r : V}
    {D : Finset (Finset V)} {F : Finset V}

/-- The separator data selected at one unsuccessful factor-criticality test.
The last three fields are consequences of the free matching assignment. -/
structure ChargeSet (J : SimpleGraph V) [DecidableRel J.Adj] (M : Finset (Sym2 V))
    (r : V) (D : Finset (Finset V)) (F : Finset V) : Prop where
  not_critical : ¬ IsFactorCritical J
  components : D ⊆ inducedCompFinsets J (gallaiD J)
  avoids : ∀ L ∈ D, r ∉ L
  separator : F ⊆ gallaiA J
  minimal : Minimal D (neighborhood J) F
  count : D.card = (gallaiA J).card
  neighbors : ∀ L ∈ D, (neighborhood J L).Nonempty
  tight : (confined D (neighborhood J) F).card = F.card
  assignment : ∃ f : ↥F ≃ ↥(confined D (neighborhood J) F),
    ∀ a, ∃ v ∈ (f a).val, s(a.val,v) ∈ M
  closed : ∀ x ∈ F ∪ (confined D (neighborhood J) F).biUnion id,
    ∀ y, s(x,y) ∈ M → y ∈ F ∪ (confined D (neighborhood J) F).biUnion id

theorem charge_set_exists {J : SimpleGraph V} [DecidableRel J.Adj]
    (hc : J.Connected) (hn : ¬ IsFactorCritical J)
    (hM : IsEdgeMatching J M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hm : r ∉ matchedFinset M) : ∃ D F, ChargeSet J M r D F := by
  obtain ⟨D,F,hD,havoid,hF,hmin,hcard,hN⟩ := exists_charge_set hc hn hM hone hm
  have hh : confined D (neighborhood J) F ⊆ inducedCompFinsets J (gallaiD J) :=
    (filter_subset _ _).trans hD
  obtain ⟨heq,hassign,hclosed⟩ := gallai_confined_assignment hM hone hm hh
    (fun L hL => havoid L (mem_filter.mp hL).1) hmin.large confined_exits
  exact ⟨D,F,hn,hD,havoid,hF,hmin,hcard,hN,heq,hassign,hclosed⟩

/-- A charged separator vertex cannot have been exposed earlier. -/
theorem ChargeSet.fresh {J : SimpleGraph V} [DecidableRel J.Adj]
    (hc : ChargeSet J M r D F) : Disjoint (gallaiD J) F :=
  (gallai_partition_props J).disjoint_DA.mono_right hc.separator

variable {G : Finset I → SimpleGraph V} [∀ S, DecidableRel (G S).Adj]
    {S T : Finset I} {j : I}

/-- The graph-specific operation needed for a flexibility step.
Whenever b is the mate of u and bz is available but uz is not,
making a single pair flexible must supply uz. Only the choices
from the charged family are required. -/
def SuppliesEdge (G : Finset I → SimpleGraph V) [∀ S, DecidableRel (G S).Adj]
    (M : Finset (Sym2 V)) (r : V) : Prop :=
  ∀ S D F, ChargeSet (G S) M r D F → ∀ b ∈ F, ∀ u z,
    s(b,u) ∈ M → u ∈ (confined D (neighborhood (G S)) F).biUnion id →
    (G S).Adj b z → ¬ (G S).Adj u z → z ∈ gallaiD (G S) →
    z ∉ (confined D (neighborhood (G S)) F).biUnion id →
    ∃ j, (G (insert j S)).Adj u z

/-- These conditions are sufficient to certify one step. -/
structure Step (G : Finset I → SimpleGraph V) [∀ S, DecidableRel (G S).Adj]
    (M : Finset (Sym2 V)) (r : V) (S : Finset I) (j : I)
    (D : Finset (Finset V)) (F : Finset V) : Prop where
  charge : ChargeSet (G S) M r D F
  new_flag : j ∉ S
  gain : gallaiD (G S) ∪ F ⊆ gallaiD (G (insert j S))

theorem step_exists (hmono : Monotone G) (hc : (G ∅).Connected)
    (hM : IsEdgeMatching (G ∅) M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hm : r ∉ matchedFinset M) (hop : SuppliesEdge G M r)
    (hn : ¬ IsFactorCritical (G S)) : ∃ j D F, Step G M r S j D F := by
  have hle : G ∅ ≤ G S := hmono (empty_subset _)
  have hMs := edge_matching_mono hle hM
  obtain ⟨D,F,hch⟩ := charge_set_exists (hc.mono hle) hn hMs hone hm
  obtain ⟨b,hb,u,z,hbu,hbz,huz,hz,hout,hnew⟩ := choose_exposure hMs hone hm
    hch.components hch.avoids hch.separator hch.minimal
  have hu : u ∈ (confined D (neighborhood (G S)) F).biUnion id := by
    obtain ⟨f,hf⟩ := hch.assignment
    obtain ⟨v,hv,he⟩ := hf ⟨b,hb⟩
    rw [edgeMatching_eq_of_mk_mem hMs hbu he]
    exact mem_biUnion.mpr ⟨_,(f ⟨b,hb⟩).property,hv⟩
  obtain ⟨j,hj⟩ := hop S D F hch b hb u z hbu hu hbz huz hz hout
  have hnext : G S ≤ G (insert j S) := hmono (subset_insert _ _)
  refine ⟨j,D,F,hch,?_,union_subset (gallaiD_mono_near hnext hMs hone) (hnew _ hnext hj)⟩
  intro h
  rw [insert_eq_of_mem h] at hj
  exact huz hj

/-- A step strictly increases the number of exposable vertices. -/
theorem Step.progress (h : Step G M r S j D F) :
    (gallaiD (G S)).card < (gallaiD (G (insert j S))).card := by
  have hle := card_le_card h.gain
  rw [card_union_of_disjoint h.charge.fresh] at hle
  have hn := card_pos.mpr h.charge.minimal.nonempty
  omega

/-- A completed run, independent of all weights. The first state
records the flags already set and the last state is factor-critical. -/
inductive Run (G : Finset I → SimpleGraph V) [∀ S, DecidableRel (G S).Adj]
    (M : Finset (Sym2 V)) (r : V) : Finset I → Finset I → Prop where
  | finish (S : Finset I) : IsFactorCritical (G S) → Run G M r S S
  | next {S T : Finset I} {j : I} {D : Finset (Finset V)} {F : Finset V} : Step G M r S j D F →
      Run G M r (insert j S) T → Run G M r S T

/-- At most one iteration for each vertex not yet exposed is enough. -/
theorem run_exists (hmono : Monotone G) (hc : (G ∅).Connected)
    (hM : IsEdgeMatching (G ∅) M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hm : r ∉ matchedFinset M) (hop : SuppliesEdge G M r) (S : Finset I) :
    ∃ T, Run G M r S T := by
  suffices ∀ n : ℕ, ∀ B : Finset I, Fintype.card V ≤ n + (gallaiD (G B)).card →
      ∃ T, Run G M r B T from this (Fintype.card V) S (Nat.le_add_right _ _)
  intro n
  induction n with
  | zero =>
    intro B h
    refine ⟨B,.finish _ ?_⟩
    by_contra hn
    obtain ⟨j,D,F,hstep⟩ := step_exists hmono hc hM hone hm hop hn
    have hlt := hstep.progress
    have hmax := card_le_univ (gallaiD (G (insert j B)))
    omega
  | succ n ih =>
    intro B h
    by_cases hn : IsFactorCritical (G B)
    · exact ⟨B,.finish _ hn⟩
    obtain ⟨j,D,F,hstep⟩ := step_exists hmono hc hM hone hm hop hn
    have hlt := hstep.progress
    obtain ⟨T,ht⟩ := ih (insert j B) (by omega)
    exact ⟨T,.next hstep ht⟩

theorem Run.critical (run : Run G M r S T) : IsFactorCritical (G T) := by
  induction run with
  | finish _ h => exact h
  | next _ _ ih => exact ih

theorem Run.subset (run : Run G M r S T) : S ⊆ T := by
  induction run with
  | finish => exact Subset.rfl
  | next _ _ ih => exact (subset_insert _ _).trans ih

/-- Every new flag accounts for at least one newly exposable vertex. -/
theorem Run.size (run : Run G M r S T) :
    T.card + (gallaiD (G S)).card ≤ S.card + (gallaiD (G T)).card := by
  induction run with
  | finish => exact le_rfl
  | next step _ ih =>
    rw [card_insert_of_notMem step.new_flag] at ih
    have hlt := step.progress
    omega

/-- Weight bound for an arbitrary run. The old exposable set is disjoint
from the current charge set, and their union is exposable afterwards.
Thus the same vertex cannot pay for two different operations. -/
theorem Run.charge_bound (run : Run G M r S T) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v)
    (hcharge : ∀ B D F, ChargeSet (G B) M r D F → 2 ≤ ∑ v ∈ F, w v) :
    2 * (T.card : ℝ) + (∑ v ∈ gallaiD (G S), w v) ≤
      2 * (S.card : ℝ) + ∑ v ∈ gallaiD (G T), w v := by
  induction run with
  | finish => exact le_rfl
  | @next B T j D F step _ ih =>
    have hgain := sum_le_sum_of_subset_of_nonneg step.gain
      (f := w) (fun v _ _ => hw v)
    rw [sum_union step.charge.fresh] at hgain
    rw [card_insert_of_notMem step.new_flag,Nat.cast_add,Nat.cast_one] at ih
    linarith only [hgain,ih,hcharge B D F step.charge]

/-- An empty initial flag set gives the desired bound by total charge. -/
theorem Run.total_charge (run : Run G M r ∅ T) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v)
    (hcharge : ∀ B D F, ChargeSet (G B) M r D F → 2 ≤ ∑ v ∈ F, w v) :
    2 * (T.card : ℝ) ≤ ∑ v, w v := by
  have he := run.charge_bound w hw hcharge
  rw [card_empty,Nat.cast_zero,mul_zero,zero_add] at he
  have hnon : 0 ≤ ∑ v ∈ gallaiD (G ∅), w v := sum_nonneg fun v _ => hw v
  have hle : (∑ v ∈ gallaiD (G T), w v) ≤ ∑ v, w v :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => hw v)
  exact (le_add_of_nonneg_right hnon).trans (he.trans hle)

/-- The structural and accounting assertions of Lemma 4.2 for an
abstract family of endpoint graphs. The output flags are chosen
before quantifying over the admissible weights. -/
theorem flexibility (hmono : Monotone G) (hc : (G ∅).Connected)
    (hM : IsEdgeMatching (G ∅) M) (hone : 2 * M.card + 1 = Fintype.card V)
    (hm : r ∉ matchedFinset M) (hop : SuppliesEdge G M r) :
    ∃ T, Run G M r ∅ T ∧ IsFactorCritical (G T) ∧ T.card + 1 ≤ Fintype.card V ∧
      ∀ w : V → ℝ, (∀ v, 0 ≤ w v) →
        (∀ S D F, ChargeSet (G S) M r D F → 2 ≤ ∑ v ∈ F, w v) →
        2 * (T.card : ℝ) ≤ ∑ v, w v := by
  obtain ⟨T,ht⟩ := run_exists hmono hc hM hone hm hop ∅
  refine ⟨T,ht,ht.critical,?_,ht.total_charge⟩
  have hpos := card_pos.mpr (show (gallaiD (G ∅)).Nonempty from
    ⟨r,(mem_gallaiD_iff _ r).mpr ⟨M,near_perfect_edge_max hM hone,hm⟩⟩)
  have hle := ht.size
  rw [card_empty] at hle
  have hmax := card_le_univ (gallaiD (G T))
  omega

end MAP.Flexibility
