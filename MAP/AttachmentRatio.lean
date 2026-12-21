/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentRows
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Comparing the ratios for all incoming attachments

The fractional point need not be the old optimum. It may reoptimize every
link value subject to the projected rows. The comparison uses the number of
purchases made by the construction of Appendix G.
-/

@[expose] public section
namespace MAP.Attachment
open Finset MAP.Lower

variable {k : ℕ} {f g : ℕ → ℝ} {s : ℕ → Choice} {x : ℕ → Table} {v : Fin 3 → ℝ}

/-- The spine triangle at v₁ is independent of every later attachment. -/
noncomputable def total (k : ℕ) (s : ℕ → Choice) (f g : ℕ → ℝ)
    (v : Fin 3 → ℝ) (x : ℕ → Table) : ℝ :=
  caterpillarCost k f g + ∑ c, v c + ∑ j ∈ sites k, siteCost (s j) (x j)

/-- Projected conditions from the leaf, backbone and triangle cuts. -/
structure Rows (k : ℕ) (s : ℕ → Choice) (f g : ℕ → ℝ)
    (v : Fin 3 → ℝ) (x : ℕ → Table) : Prop where
  tree : CaterpillarRows k f g
  first : TriangleRows v 0 1
  later : ∀ j ∈ sites k, SiteRows (s j) (f j + g j) (x j)

theorem fractional_lower (hk : 2 ≤ k) (hr : Rows k s f g v x) :
    fractionalCost k - 3 * (D k s).card + ((H k s).card : ℝ) / 8 -
      ((W k s).card : ℝ) / 2 ≤ total k s f g v x := by
  have b := left_charge hr.tree s
  have c := triangle_lower hr.first
  have ha := sum_le_sum (s := sites k) fun j hj => site_lower (hr.later j hj)
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,
    ← sum_filter,← sum_filter,← sum_filter] at ha
  change (∑ _j ∈ sites k, (9:ℝ)/2) - (∑ _j ∈ D k s, (3:ℝ)) +
      (∑ j ∈ H k s, (1-(f j+g j))/2) - (∑ _j ∈ W k s, (1:ℝ)/2) ≤ _ at ha
  simp only [sum_const,nsmul_eq_mul,card_sites (by omega : 1 ≤ k),
    Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at ha
  unfold total
  rw [← fractional_formula (by omega : 1 ≤ k),Nat.cast_sub (by omega : 2 ≤ 3*k),
    Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  linarith only [ha,b,c]

/-- Number of bought triangle links at a site. Every retained triangle
uses a spanning path except the one opposite a saving attachment. -/
def siteCount (a : Choice) : ℕ :=
  ∑ t : Fin 3, if a.present t then (if a.save && t == a.slot then 1 else 2) else 0

def count (k : ℕ) (s : ℕ → Choice) : ℕ :=
  k + 1 + 2 + ∑ j ∈ sites k, siteCount (s j)

theorem site_count (a : Choice) : siteCount a + (if a.drop then 4 else 0) +
    (if a.save then 1 else 0) = 6 := by
  rcases a with ⟨d,c⟩ | ⟨d,c⟩ <;> cases d <;>
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;> decide

theorem integral_count (hk : 2 ≤ k) (s : ℕ → Choice) :
    count k s + 4*(D k s).card + (W k s).card = integralCost k := by
  have h := sum_congr (s₁ := sites k) rfl (fun j _ => site_count (s j))
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at h
  change (∑ j ∈ sites k, siteCount (s j)) + (∑ _j ∈ D k s, (4:ℕ)) +
    (∑ _j ∈ W k s, (1:ℕ)) = ∑ _j ∈ sites k, (6:ℕ) at h
  simp only [sum_const,smul_eq_mul,mul_one,card_sites (by omega : 1 ≤ k)] at h
  unfold count integralCost
  omega

theorem cost_deficit (hk : 2 ≤ k) :
    42 * fractionalCost k - 31 * (integralCost k : ℝ) =
    (13 + 14 * (-1/2 : ℝ)^k)/3 := by
  rw [integralCost,Nat.cast_sub (by omega : 3 ≤ 7*k),Nat.cast_mul]
  norm_num [fractionalCost]
  ring

theorem old_strict (hk : 2 ≤ k) : 31 * (integralCost k : ℝ) < 42 * fractionalCost k := by
  have h := (p_bounds k).1
  unfold p at h
  linarith only [cost_deficit hk,h]

/-- Even with reoptimized site weights the deficit increases strictly
if any incoming endpoint leaves the two outer arm positions. -/
theorem deficit (hk : 2 ≤ k) (hr : Rows k s f g v x) :
    31 * (count k s : ℝ) - 42 * total k s f g v x ≤
    31 * (integralCost k : ℝ) - 42 * fractionalCost k -
    13/4 * (H k s).card - 8 * (W k s).card := by
  have hI := integral_count hk s
  have hD := removed_le k s
  have he : (count k s : ℝ) + 4*(D k s).card + (W k s).card = integralCost k :=
    by exact_mod_cast hI
  have hd : ((D k s).card : ℝ) ≤ (H k s).card + (W k s).card := by exact_mod_cast hD
  linarith only [he,hd,fractional_lower hk hr]


/-- The numeric comparison is against the actual ratio at k, not just
its limiting value. -/
theorem ratio_le (hk : 2 ≤ k) (hr : Rows k s f g v x) :
    0 < total k s f g v x ∧
    (count k s : ℝ) / total k s f g v x ≤ ratio k ∧
    ((H k s ∪ W k s).Nonempty → (count k s : ℝ) / total k s f g v x < ratio k) := by
  have hh : (0 : ℝ) ≤ (H k s).card := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ (W k s).card := Nat.cast_nonneg _
  have lo : 0 < fractionalCost k := fractionalCost_pos (by omega)
  have io : 0 < (integralCost k : ℝ) :=
    Nat.cast_pos.mpr (by unfold integralCost; omega)
  have ip : 0 ≤ (count k s : ℝ) := Nat.cast_nonneg _
  have hn : (count k s : ℝ) ≤ integralCost k :=
    Nat.cast_le.mpr (by have := integral_count hk s; omega)
  have h := deficit hk hr
  have hs := old_strict hk
  have hp : 0 < total k s f g v x := by linarith only [ip,h,hh,hw,hs]
  have hm := mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hs.le)
  have hl := mul_le_mul_of_nonneg_right h io.le
  refine ⟨hp,(div_le_div_iff₀ hp lo).mpr ?_,?_⟩
  · linarith only [hm,hl,mul_nonneg hh io.le,mul_nonneg hw io.le]
  rintro ⟨j,hj⟩
  apply (div_lt_div_iff₀ hp lo).mpr
  rcases mem_union.mp hj with hH | hW
  · have hh' : (0 : ℝ) < (H k s).card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hH⟩)
    linarith only [hm,hl,mul_pos hh' io,mul_nonneg hw io.le]
  · have hw' : (0 : ℝ) < (W k s).card := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hW⟩)
    linarith only [hm,hl,mul_nonneg hh io.le,mul_pos hw' io]

end MAP.Attachment
