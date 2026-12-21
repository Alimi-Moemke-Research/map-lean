/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SavingWeights
public import SparseInput
public import MAP.SparseCore
public import WeightSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Appendix D. Testing threshold classes and small-link mass

For threshold 1/q, multiply the numerator of each coordinate by q.
Comparisons with the common denominator give all three classes. The
scaled vector uses the same denominator, so its cut capacity also
decides the strict half-threshold test for the original small links.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset Turing.MultiTapeTM WCut

variable (I : Input) (p : Face.Point) (q : ℕ)

def scaledNum (k : ℕ) : ℕ := lookupW (Saving.weights I.2.2 p) k * q

def big : List ℕ :=
  (I.2.2.map Prod.fst).filter fun k => decide (¬ scaledNum I p q k + p.2 < q * p.2)

def mid : List ℕ :=
  (I.2.2.map Prod.fst).filter fun k => decide
    (¬ scaledNum I p q k < p.2) && decide (scaledNum I p q k + p.2 < q * p.2)

/-- Scale only the small coordinates not yet purchased. -/
def scaled (A : List ℕ) : Face.Point :=
  (I.2.2.map fun e =>
    let n := scaledNum I p q e.1
    if 0 < n ∧ n < p.2 ∧ e.1 ∉ A then (n : ℤ) else 0, p.2)

def light (row : List ℕ) : Bool :=
  let W := Saving.weights I.2.2 (scaled I p q [])
  decide (2 * capacityList (asGraph I.1 I.2.2 W).2 row < p.2)

abbrev encThreshold := encProd (encProd encInput Face.encPoint) encNat

@[fun_prop] theorem scaledNum_polytime :
    ComputableInPolyTime (fun x : ((Input × Face.Point) × ℕ) × ℕ =>
        scaledNum x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encThreshold encNat) encNat := by
  have hp := ComputableInPolyTime.fst encThreshold encNat
  have hw := Saving.weights_polytime.comp (hp.fst'.fst'.snd'.snd'.prod hp.fst'.snd')
  have hn := lookupW_polytime.comp (hw.prod (ComputableInPolyTime.snd encThreshold encNat))
  exact ComputableInPolyTime.binary_mul.comp (hn.prod hp.snd')

@[fun_prop] theorem big_polytime :
    ComputableInPolyTime (fun x : (Input × Face.Point) × ℕ => big x.1.1 x.1.2 x.2)
      encThreshold encNames := by
  unfold big
  apply ComputableInPolyTime.filterWithInput (encA := encNat) <;> fun_prop

@[fun_prop] theorem mid_polytime :
    ComputableInPolyTime (fun x : (Input × Face.Point) × ℕ => mid x.1.1 x.1.2 x.2)
      encThreshold encNames := by
  unfold mid
  apply ComputableInPolyTime.filterWithInput (encA := encNat) <;> fun_prop

@[fun_prop] theorem scaled_polytime :
    ComputableInPolyTime (fun x : ((Input × Face.Point) × ℕ) × List ℕ =>
        scaled x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encThreshold encNames) Face.encPoint := by
  let d := encProd encThreshold encNames
  have hg := ComputableInPolyTime.fst encThreshold encNames
  have hp := ComputableInPolyTime.fst d encRow
  have hr := ComputableInPolyTime.snd d encRow
  have hn := scaledNum_polytime.comp (hp.fst'.prod hr.fst')
  have hpos := ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 0) hn
  have hlt := ComputableInPolyTime.binary_lt' hn hp.fst'.fst'.snd'.snd'
  have hout := ComputableInPolyTime.decide_not (ComputableInPolyTime.decide_mem hp.snd' hr.fst')
  have hk := ComputableInPolyTime.decide_and hpos (ComputableInPolyTime.decide_and hlt hout)
  have hs := hk.ite (ComputableInPolyTime.intBin_natCast.comp hn) (ComputableInPolyTime.const 0)
  unfold scaled
  apply ComputableInPolyTime.prod
  · apply ComputableInPolyTime.mapWithInput hg.fst'.fst'.snd'.snd'
    refine hs.of_enc_eq ?_
    intro x
    simp only [Function.comp_apply,decide_eq_true_eq]
  · exact hg.fst'.snd'.snd'

@[fun_prop] theorem light_polytime :
    ComputableInPolyTime (fun x : ((Input × Face.Point) × ℕ) × List ℕ =>
        light x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encThreshold encNames) encBool := by
  let d := encProd encThreshold encNames
  have hp := ComputableInPolyTime.fst encThreshold encNames
  have ht := hp.fst'.fst'.snd'.snd'
  have hu := scaled_polytime.comp (hp.prod (ComputableInPolyTime.const []))
  have hw := Saving.weights_polytime.comp (ht.prod hu)
  have hg := asGraph_polytime.comp ((hp.fst'.fst'.fst'.prod ht).prod hw)
  have hc := capacityList_polytime.comp (hg.snd'.prod (ComputableInPolyTime.snd encThreshold encNames))
  have hd := ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.const (encIn := d) 2).prod hc)
  exact ComputableInPolyTime.binary_lt' hd hp.fst'.snd'.snd'

@[simp] theorem scaled_length (A : List ℕ) : (scaled I p q A).1.length = I.2.2.length := by
  simp [scaled]

@[simp] theorem scaled_denom (A : List ℕ) : (scaled I p q A).2 = p.2 := rfl

variable (h : Valid I) (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (hx : (network I h).LPFeasible (Face.decode I h p)) (hq : 4 ≤ q)

include hp hd hx in
private theorem normalized (e : Entry I.2.2) :
    (scaledNum I p q e.val.1 : ℝ) / p.2 = Face.decode I h p e / (1 / (q : ℝ)) := by
  have he := Saving.value_decode I h p hp hd (fun d => (hx.1 d).1)
  rw [← he,Saving.value,one_div,div_inv_eq_mul,div_mul_eq_mul_div,scaledNum,Nat.cast_mul]

include hp hd hx hq

private theorem threshold (e : Entry I.2.2) :
    let n := scaledNum I p q e.val.1
    let x := Face.decode I h p e
    let t := 1 / (q : ℝ)
    (0 < n ↔ 0 < x) ∧ (n < p.2 ↔ x < t) ∧ (n + p.2 < q * p.2 ↔ x < 1 - t) := by
  have hd' : (0 : ℝ) < p.2 := by exact_mod_cast hd
  have ht : (0 : ℝ) < 1 / q := one_div_pos.mpr (by exact_mod_cast (show 0 < q by omega))
  have hn := normalized I p q h hp hd hx e
  dsimp only
  constructor
  · rw [← div_pos_iff_of_pos_right ht,← hn,div_pos_iff_of_pos_right hd']
    exact_mod_cast Iff.rfl
  constructor
  · rw [← div_lt_one ht,← hn,div_lt_one hd']
    exact_mod_cast Iff.rfl
  · rw [← div_lt_div_iff_of_pos_right ht,← hn,sub_div,one_div_one_div,div_self ht.ne',
      div_lt_iff₀ hd',sub_mul,one_mul,lt_sub_iff_add_lt]
    exact_mod_cast Iff.rfl

theorem big_spec :
    selection I.2.2 (big I p q) = Sparse.large (Face.decode I h p) (1 / (q : ℝ)) := by
  ext e
  have ht := (threshold I p q h hp hd hx hq e).2.2
  simp only [mem_selection,big,List.mem_filter,decide_eq_true_eq,key_mem e,true_and,
    Sparse.large,mem_filter,mem_univ]
  exact (not_congr ht).trans not_lt

theorem mid_spec :
    selection I.2.2 (mid I p q) = Sparse.medium (Face.decode I h p) (1 / (q : ℝ)) := by
  ext e
  obtain ⟨hl,hu⟩ := (threshold I p q h hp hd hx hq e).2
  simp only [mem_selection,mid,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,
    key_mem e,true_and,Sparse.medium,mem_filter,mem_univ]
  exact and_congr ((not_congr hl).trans not_lt) hu

theorem scaled_decode (A : List ℕ) (e : Entry I.2.2) :
    Face.decode I h (scaled I p q A) e =
      if e ∈ Sparse.small (Face.decode I h p) (1 / (q : ℝ)) \ selection I.2.2 A
      then Face.decode I h p e / (1 / (q : ℝ)) else 0 := by
  have hn := normalized I p q h hp hd hx e
  obtain ⟨hl,hu,_⟩ := threshold I p q h hp hd hx hq e
  have hv : Face.decode I h (scaled I p q A) e =
      ((if 0 < scaledNum I p q e.val.1 ∧ scaledNum I p q e.val.1 < p.2 ∧ e.val.1 ∉ A
        then (scaledNum I p q e.val.1 : ℤ) else 0 : ℤ) : ℝ) / p.2 := by
    obtain ⟨i,rfl⟩ := (Face.indexEquiv I.2.2 h.2).surjective e
    rw [Face.decode_get,Face.indexEquiv_get]
    simp [scaled,List.getD,i.isLt]
  rw [hv]
  simp only [Sparse.small,mem_sdiff,mem_filter,mem_univ,true_and,mem_selection,
    ← hl,← hu,and_assoc]
  split <;> simp [hn]

private theorem scaled_mass (row : List ℕ) :
    let W := Saving.weights I.2.2 (scaled I p q [])
    (capacityList (asGraph I.1 I.2.2 W).2 row : ℝ) / p.2 =
      Sparse.mass (network I h) (Face.decode I h p) (1 / (q : ℝ)) (shore I row) /
        (1 / (q : ℝ)) := by
  let W := Saving.weights I.2.2 (scaled I p q [])
  let S := shore I row
  have he : capacityList (asGraph I.1 I.2.2 W).2 row =
      ∑ e ∈ Cslib.Multigraph.edgeCut (network I h).paid S, lookupW W e.val.1 := by
    rw [capacityList_eq]
    exact asGraph_capacity h.2 W (T := S) (fun v =>
      List.mem_toFinset.trans (mem_shore I row).symm)
  have ht : (0 : ℝ) < 1 / q := one_div_pos.mpr (by exact_mod_cast (show 0 < q by omega))
  have hs : ∀ e, 0 ≤ Face.decode I h (scaled I p q []) e := by
    intro e
    rw [scaled_decode I p q h hp hd hx hq]
    split
    · exact div_nonneg (hx.1 e).1 ht.le
    · exact le_rfl
  have hw : Saving.value (t := I.2.2) W p.2 = Face.decode I h (scaled I p q []) :=
    Saving.value_decode I h _ (scaled_length _ _ _ _) hd hs
  have hz : selection I.2.2 [] = ∅ := by ext; simp
  dsimp only
  rw [he,Nat.cast_sum,div_eq_mul_inv,sum_mul]
  change (∑ e ∈ Cslib.Multigraph.edgeCut (network I h).paid S, Saving.value W p.2 e) = _
  rw [hw]
  simp only [scaled_decode I p q h hp hd hx hq,hz,sdiff_empty,sum_ite_mem,
    Sparse.mass,div_eq_mul_inv,← sum_mul,S]

theorem light_spec (row : List ℕ) :
    light I p q row = true ↔
      Sparse.mass (network I h) (Face.decode I h p) (1 / (q : ℝ)) (shore I row) <
        (1 / (q : ℝ)) / 2 := by
  have hd' : (0 : ℝ) < p.2 := by exact_mod_cast hd
  have ht : (0 : ℝ) < 1 / q := one_div_pos.mpr (by exact_mod_cast (show 0 < q by omega))
  have hs := scaled_mass I p q h hp hd hx hq row
  have he (m : ℝ) : m < (1 / (q : ℝ)) / 2 ↔ m / (1 / (q : ℝ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ ht (by norm_num),one_mul,lt_div_iff₀ (by norm_num)]
  simp only [light,decide_eq_true_eq]
  rw [he,← hs,div_lt_div_iff₀ hd' (by norm_num),one_mul,mul_comm _ (2 : ℝ)]
  exact_mod_cast Iff.rfl

end MAP.Backend.Thin
