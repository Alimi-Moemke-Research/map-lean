/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceDecode
public import MAP.SparseAverage
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Appendix D. A finite list of thresholds for every averaging bound

For a point with denominator d, each nonzero coordinate and each
nonzero distance from one is at least 1/d in absolute value. Once a
threshold is strictly smaller than 1/d, all three classes are constant
and the small-link weight vanishes. We therefore stop the list of
dyadic thresholds at the bit length of d, independently of n.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset MAP.Sparse Turing.MultiTapeTM

/-- Binary denominators of the thresholds, starting at four. -/
def denoms (p : Face.Point) : List ℕ :=
  (List.range (p.2.size + 1)).map fun i => 2 ^ (i + 2)

@[fun_prop] theorem denoms_polytime :
    ComputableInPolyTime denoms Face.encPoint encNames := by
  have hs := ComputableInPolyTime.binary_size.comp
    (ComputableInPolyTime.snd Face.encVec encNat)
  have hr := ComputableInPolyTime.range.comp
    (ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 1))
  have hp := ComputableInPolyTime.binary_two_pow.comp
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.const 2))
  exact hp.map.comp hr

theorem denoms_ge {p : Face.Point} {q : ℕ} (hq : q ∈ denoms p) : 4 ≤ q := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ i + 2 by omega)

theorem denoms_mem (p : Face.Point) {i : ℕ} (hi : i ≤ p.2.size) :
    2 ^ (i + 2) ∈ denoms p :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩

private theorem grid_gap (a : ℤ) {d : ℕ} (hd : 0 < d) :
    (0 < (a : ℝ) / d → 1 / (d : ℝ) ≤ a / d) ∧
    ((a : ℝ) / d < 1 → (a : ℝ) / d ≤ 1 - 1 / (d : ℝ)) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  constructor
  · intro h
    have ha : (0 : ℤ) < a := by exact_mod_cast (div_pos_iff_of_pos_right hd').mp h
    apply div_le_div_of_nonneg_right _ hd'.le
    exact_mod_cast (show (1 : ℤ) ≤ a by omega)
  · intro h
    have ha : a < (d : ℤ) := by exact_mod_cast (div_lt_one hd').mp h
    rw [le_sub_iff_add_le,← add_div,div_le_one hd']
    exact_mod_cast (show a + 1 ≤ (d : ℤ) by omega)

variable (I : Input) (h : Valid I) (p : Face.Point)

/-- Below the grid spacing each positive nonunit is medium. -/
private theorem stable_classes (hd : 0 < p.2) {t : ℝ} (ht : 0 < t)
    (htd : t < 1 / (p.2 : ℝ)) :
    small (Face.decode I h p) t = ∅ ∧
    medium (Face.decode I h p) t = BasicPoint.fractional (Face.decode I h p) ∧
    large (Face.decode I h p) t = univ.filter (fun e => 1 ≤ Face.decode I h p e) := by
  have hgap (e : Entry I.2.2) :
      (0 < Face.decode I h p e → t < Face.decode I h p e) ∧
      (Face.decode I h p e < 1 → Face.decode I h p e < 1 - t) := by
    obtain ⟨hl,hu⟩ := grid_gap (p.1.getD ((Face.indexEquiv I.2.2 h.2).symm e).val 0) hd
    exact ⟨fun h => htd.trans_le (hl h),fun h => (hu h).trans_lt (sub_lt_sub_left htd _)⟩
  refine ⟨?_,?_,?_⟩
  · apply eq_empty_of_forall_notMem
    intro e he
    obtain ⟨_,hp,hlt⟩ := mem_filter.mp he
    exact (hgap e).1 hp |>.not_ge hlt.le
  · ext e
    rw [medium,mem_filter,and_iff_right (mem_univ _),BasicPoint.mem_fractional]
    exact ⟨fun h => ⟨ht.trans_le h.1,h.2.trans (sub_lt_self _ ht)⟩,
      fun h => ⟨((hgap e).1 h.1).le,(hgap e).2 h.2⟩⟩
  · ext e
    simp only [large,mem_filter,mem_univ,true_and]
    exact ⟨fun h => le_of_not_gt fun h' => (not_lt.mpr h) ((hgap e).2 h'),
      fun h => (sub_lt_self _ ht).le.trans h⟩


/-- Raising a sufficiently small threshold leaves the irregular vertices
unchanged and can only decrease the term involving the excess. -/
private theorem stable_bound (hd : 0 < p.2)
    (he : 0 ≤ excess (network I h) (Face.decode I h p))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1 / (p.2 : ℝ)) :
    let G := network I h
    let x := Face.decode I h p
    (N G x t : ℝ) + 5 * excess G x / (3 * t) + 6 * weight x t ≤
      (N G x s : ℝ) + 5 * excess G x / (3 * s) + 6 * weight x s := by
  let G := network I h
  let x := Face.decode I h p
  obtain ⟨hs₀,hs₁,hs₂⟩ := stable_classes I h p hd hs (hst.trans_lt ht)
  obtain ⟨ht₀,ht₁,ht₂⟩ := stable_classes I h p hd (hs.trans_le hst) ht
  have hir : irregular G x t = irregular G x s := by
    ext v
    rw [mem_irregular,mem_irregular,Regular,Regular]
    rw [ht₁.trans hs₁.symm,ht₂.trans hs₂.symm]
  dsimp only
  rw [N,N,hir,weight,weight,hs₀,ht₀,sum_empty,sum_empty]
  exact add_le_add_left (add_le_add_right
    (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) he) (by positivity)
      (mul_le_mul_of_nonneg_left hst (by norm_num))) _) _

theorem denoms_spec (I : Input) (h : Valid I) (hi : (network I h).IsInstance)
    (p : Face.Point) (_hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (hx : (network I h).LPFeasible (Face.decode I h p)) {n : ℕ} (hn : 0 < n) :
    ∃ q ∈ denoms p,
      let G := network I h
      let x := Face.decode I h p
      let t := 1 / (q : ℝ)
      0 < t ∧ t ≤ 1 / 4 ∧
        (N G x t : ℝ) + 5 * excess G x / (3 * t) + 6 * weight x t ≤
        ((Fintype.card (Vtx I) : ℝ) + 12 * (BasicPoint.support x).card) / n +
          10 * (2 : ℝ) ^ (n + 2) * excess G x := by
  obtain ⟨i,_,hbound⟩ := average_dyadic hi hx hn
  let j := min i p.2.size
  refine ⟨2 ^ (j + 2),denoms_mem p (min_le_right _ _),?_⟩
  dsimp only
  rw [Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨dyadic_pos j,dyadic_le j,?_⟩
  rcases le_total i p.2.size with hij|hji
  · rw [show j = i from min_eq_left hij]
    exact hbound
  have hj : j = p.2.size := min_eq_right hji
  have hgap : dyadic j < 1 / (p.2 : ℝ) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    rw [hj]
    exact_mod_cast Nat.size_le.mp (Nat.le_add_right p.2.size 2)
  have hle : dyadic i ≤ dyadic j :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (min_le_left _ _) 2))
  have hnn : 0 ≤ ∑ v, (network I h).excess (Face.decode I h p) v :=
    sum_nonneg fun v _ => (network I h).excess_nonneg hi.1 hx.2 v
  rw [sum_vertex_excess _ _ hi.2.1] at hnn
  exact (stable_bound I h p hd (by linarith only [hnn]) (dyadic_pos i) hle hgap).trans hbound

end MAP.Backend.Thin
