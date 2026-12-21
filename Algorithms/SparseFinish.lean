/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparseClasses
public import HalfSolver
public import MAP.SparseRound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Final rounding for the sparse case

After the second purchase, every large or purchased link has value one.
The remaining medium links have value one half. The four-unit cut
inequalities certify the half-integral instance, and the length bound
counts the actual keys produced by the half-integral algorithm.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset MAP.Sparse Cslib.Multigraph Cslib.WeightedCut Turing.MultiTapeTM

def finish (I : Input) (p : Face.Point) (q : ℕ) (A Z R : List ℕ) : List ℕ :=
  roundHalf (I,big I p q ++ A ++ Z ++ R,(mid I p q).filter fun i => decide (i ∉ Z))

abbrev FinishInput := ((((Input × Face.Point) × ℕ) × List ℕ) × List ℕ) × List ℕ
abbrev encFinishInput := encProd (encProd (encProd encThreshold encNames) encNames) encNames

@[fun_prop] theorem finish_polytime :
    ComputableInPolyTime (fun x : FinishInput =>
      finish x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.1.2 x.1.2 x.2)
      encFinishInput encNames := by
  have b := ComputableInPolyTime.id' (encIn := encFinishInput)
  have th := b.fst'.fst'.fst'
  have first := (ComputableInPolyTime.listAppend encNat).comp
    ((big_polytime.comp th).prod b.fst'.fst'.snd')
  have second := (ComputableInPolyTime.listAppend encNat).comp (first.prod b.fst'.snd')
  have ones := (ComputableInPolyTime.listAppend encNat).comp (second.prod b.snd')
  have halves := ComputableInPolyTime.filterWith
    (show ComputableInPolyTime (fun x : List ℕ × ℕ => decide (x.2 ∉ x.1))
      (encProd encNames encNat) encBool by fun_prop) b.fst'.snd' (mid_polytime.comp th)
  exact roundHalf_polytime.comp (th.fst'.fst'.prod (ones.prod halves))

private theorem rawCap_append {vs : List ℕ} (a b : List (ℕ × ℕ))
    (S : Finset {v // v ∈ vs}) :
    rawCap vs (a ++ b) S = rawCap vs a S + rawCap vs b S :=
  List.countP_append ..

private theorem round_count (I : Input) (h : Valid I) (O H : List ℕ)
    (hd : Disjoint (selection I.2.2 O) (selection I.2.2 H))
    (hcut : ∀ S, IsNonTrivialCut S →
      4 ≤ 2 * ((edgeCut (network I h).free S).card +
        (edgeCut (network I h).paid S ∩ selection I.2.2 O).card) +
        (edgeCut (network I h).paid S ∩ selection I.2.2 H).card) :
    let ys := roundHalf (I,O,H)
    ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
    (network I h).Feasible (selection I.2.2 ys) ∧
    (ys.length : ℝ) ≤ (selection I.2.2 O).card + 2 / 3 * (selection I.2.2 H).card := by
  have hf : (network I h).LPFeasible (decodeHalf I O H) := by
    apply (decodeHalf_feasible_iff I O H h).mpr
    intro S hS
    change 4 ≤ EvenCuts.cap (Sum.elim (network I h).free (network I h).paid) _ S
    rw [← rawCap_scaledGraph I O H h hd S]
    simp only [scaledGraph,rawCap_append,rawCap_rows h.1,rawCap_selected h.2]
    have := hcut S hS
    simp only [network] at this
    omega
  have hi := decodeHalf_integral I O H
  have ho := decodeHalf_ones I O H
  have hh := decodeHalf_halves I O H hd
  obtain ⟨hn,hk,hf',_,hc⟩ := half_integral_polytime.2 I h O H _ hf hi ho hh
  rw [Half.sum_values _ hi,← ho,← hh] at hc
  exact ⟨hn,hk,hf',by linarith only [hc]⟩

variable (I : Input) (p : Face.Point) (q : ℕ) (A Z R : List ℕ)
    (h : Valid I) (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (hx : (network I h).LPFeasible (Face.decode I h p)) (hq : 4 ≤ q)

local notation "x" => (Face.decode I h p)
local notation "t" => (1 / (q : ℝ))
local notation "A₀" => (selection (Prod.snd (Prod.snd I)) A)
local notation "Z₀" => (selection (Prod.snd (Prod.snd I)) Z)
local notation "R₀" => (selection (Prod.snd (Prod.snd I)) R)
local notation "T₀" => ((large x t ⊔ A₀) ⊔ Z₀)
local notation "M₀" => (medium x t \ Z₀)

include hp hd hx hq in
theorem finish_spec (ha : A₀ ⊆ small x t)
    (hcost : ((A₀).card : ℝ) ≤ 2 * weight x t) (hz : Z₀ ⊆ medium x t)
    (hr : R₀ ⊆ small x t \ A₀)
    (hc : ((R₀).card : ℝ) ≤ 2 * (↑(2 : ℕ) : ℝ) * ∑ e ∈ small x t \ A₀, x e / t)
    (hcut : ∀ S, IsNonTrivialCut S →
      4 ≤ 2 * ((edgeCut (network I h).free S).card + (edgeCut (network I h).paid S ∩ T₀).card) +
        (edgeCut (network I h).paid S ∩ M₀).card + 2 * (edgeCut (network I h).paid S ∩ R₀).card) :
    let ys := finish I p q A Z R
    ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).Feasible (selection I.2.2 ys) ∧
      (ys.length : ℝ) ≤ (large x t).card + 2 / 3 * (medium x t).card +
        ((Z₀).card : ℝ) / 3 + 6 * weight x t := by
  have ht : 0 < t := by
    have : 0 < q := by omega
    positivity
  have ht' : t ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  have hl : Disjoint (large x t) (medium x t) := by
    refine disjoint_left.mpr fun e he hm => ?_
    exact (mem_filter.mp hm).2.2.not_ge (mem_filter.mp he).2
  have hs : Disjoint (small x t) (medium x t) := by
    refine disjoint_left.mpr fun e he hm => ?_
    exact (mem_filter.mp he).2.2.not_ge (mem_filter.mp hm).2.1
  have hru : R₀ ⊆ small x t := hr.trans sdiff_subset
  have hrt : Disjoint T₀ R₀ := by
    refine disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨?_,?_⟩,
      hs.symm.mono hz hru⟩
    · refine disjoint_left.mpr fun e he her => ?_
      have h₁ := (mem_filter.mp he).2
      have h₂ := (mem_filter.mp (hru her)).2.2
      linarith only [h₁,h₂,ht']
    · exact disjoint_left.mpr fun e he her => (mem_sdiff.mp (hr her)).2 he
  have hdis : Disjoint (T₀ ∪ R₀) M₀ :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨hl.mono_right sdiff_subset,
        hs.mono ha sdiff_subset⟩,disjoint_sdiff_self_right⟩,
      hs.mono hru sdiff_subset⟩
  have he (S : Finset (Vtx I)) (hS : IsNonTrivialCut S) :
      4 ≤ 2 * ((edgeCut (network I h).free S).card +
        (edgeCut (network I h).paid S ∩ (T₀ ∪ R₀)).card) +
        (edgeCut (network I h).paid S ∩ M₀).card := by
    rw [inter_union_distrib_left,card_union_of_disjoint
      (hrt.mono inter_subset_right inter_subset_right)]
    have := hcut S hS
    omega
  let O := big I p q ++ A ++ Z ++ R
  let H := (mid I p q).filter fun i => decide (i ∉ Z)
  have ho : selection I.2.2 O = T₀ ∪ R₀ := by
    simp only [O,selection_append,big_spec I p q h hp hd hx hq]
  have hh : selection I.2.2 H = M₀ := by
    rw [← mid_spec I p q h hp hd hx hq]
    ext e
    simp [H]
  rw [← ho,← hh] at hdis
  obtain ⟨hn,hk,hf,hb⟩ := round_count I h O H hdis (by rw [ho,hh]; exact he)
  rw [ho,hh] at hb
  have hw : (∑ e ∈ small x t \ A₀, x e / t) ≤ weight x t :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun e hu _ => (small_box x t ht e hu).1)
  have hm : ((M₀).card : ℝ) + (Z₀).card = (medium x t).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hz
  have htcard : ((T₀ ∪ R₀).card : ℝ) ≤
      (large x t).card + ((A₀).card : ℝ) + (Z₀).card + (R₀).card := by
    have hu := card_union_le (large x t) A₀
    have hv := card_union_le (large x t ∪ A₀) Z₀
    have hw' := card_union_le T₀ R₀
    exact_mod_cast hw'.trans (Nat.add_le_add_right
      (hv.trans (Nat.add_le_add_right hu _)) _)
  norm_num only [Nat.cast_ofNat] at hc
  change _ ∧ _ ∧ _ ∧ ((roundHalf (I,O,H)).length : ℝ) ≤ _
  exact ⟨hn,hk,hf,by linarith only [hb,hc,hw,hm,htcard,hcost]⟩

end MAP.Backend.Thin
