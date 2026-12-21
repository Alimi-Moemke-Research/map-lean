/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.GapFormula
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Changing the incoming attachments in the caterpillar

The site indexed by j in {1,...,k-1} is the one at v_{j+1}. Its incoming
link is g_{j-1}. The three triangle slots are the spine, A, B, in that order.
The twelve choices at each site are independent. The input to the fractional
comparison consists of the caterpillar rows and the projected corner rows.
-/

@[expose] public section
namespace MAP.Attachment
open Finset MAP.Lower

/-- On the spine, corner zero is pendant, one is left and two is right.
On either arm, zero is the outer corner and one and two are middle corners. -/
inductive Choice where
  | spine (remove : Bool) (corner : Fin 3)
  | arm (side : Bool) (corner : Fin 3)
  deriving DecidableEq

namespace Choice

def drop : Choice → Bool
  | .spine d _ => d
  | .arm _ _ => false

def left : Choice → Bool
  | .spine _ c => c == 1
  | .arm _ _ => false

def save : Choice → Bool
  | .spine _ c => c != 1
  | .arm _ c => c != 0

def slot : Choice → Fin 3
  | .spine _ _ => 0
  | .arm false _ => 1
  | .arm true _ => 2

def port : Choice → Fin 3
  | .spine _ c | .arm _ c => c

def present (a : Choice) (t : Fin 3) : Bool := !a.drop || t == 0

theorem drop_cases {a : Choice} (hd : a.drop) : a.left ∨ a.save := by
  cases a with
  | spine d c => simp [left,save]; tauto
  | arm => simp [drop] at hd

theorem exclusive (a : Choice) (hl : a.left) : ¬ a.save := by
  cases a with
  | spine d c => simp [left] at hl; simp [save,hl]
  | arm => simp [left] at hl

end Choice

def sites (k : ℕ) := (range k).erase 0

def D (k : ℕ) (s : ℕ → Choice) := (sites k).filter fun j => (s j).drop
def H (k : ℕ) (s : ℕ → Choice) := (sites k).filter fun j => (s j).left
def W (k : ℕ) (s : ℕ → Choice) := (sites k).filter fun j => (s j).save

theorem card_sites {k : ℕ} (hk : 1 ≤ k) : (sites k).card = k - 1 := by
  rw [sites,card_erase_of_mem (mem_range.mpr hk),card_range]

theorem removed_le (k : ℕ) (s : ℕ → Choice) :
    (D k s).card ≤ (H k s).card + (W k s).card := by
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro j hj
  obtain ⟨hm,hc⟩ := mem_filter.mp hj
  rcases Choice.drop_cases hc with h | h
  · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hm,h⟩))
  · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hm,h⟩))

variable {k : ℕ} {f g : ℕ → ℝ}

/-- The error in the original mass at one step. -/
noncomputable def excess (f g : ℕ → ℝ) (i : ℕ) := f i + g i - p i

/-- Every negative error is paid for by at most half the preceding
positive error. This gives the bound for any subset of the indices. -/
theorem subset_charge (hr : CaterpillarRows k f g) (S : Finset ℕ) (hs : S ⊆ range k) :
    (∑ i ∈ S, excess f g i) ≤
      2 * (caterpillarCost k f g - ∑ i ∈ range (k + 1), p i) := by
  let d := excess f g
  let R (n : ℕ) := 2 * (∑ i ∈ range (n+1), d i) - ∑ i ∈ range n, if i ∈ S then d i else 0
  have inv (n : ℕ) (hn : n ≤ k) : 0 ≤ R n ∧ 2 * d n ≤ R n := by
    induction n with
    | zero =>
      have h : 0 ≤ d 0 := by simpa [d,excess] using sub_nonneg.mpr hr.2.1
      simp only [R,sum_range_succ,sum_range_zero,zero_add,sub_zero]
      constructor <;> linarith
    | succ n ih =>
      obtain ⟨h0,h1⟩ := ih (by omega)
      have next : R (n+1) = R n + 2*d (n+1) - (if n ∈ S then d n else 0) := by
        unfold R
        rw [sum_range_succ _ (n+1),sum_range_succ (fun i => if i ∈ S then d i else 0) n]
        ring
      obtain ⟨ha,hb⟩ := hr.2.2 n hn
      have hstep : 0 ≤ d n + 2 * d (n+1) := by
        unfold d excess
        linarith only [ha,hb,p_succ n]
      rw [next]
      split <;> constructor <;> linarith only [h0,h1,hstep]
  have h := (inv k le_rfl).1
  unfold R at h
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs] at h
  apply sub_nonneg.mp at h
  simpa only [d,excess,sum_sub_distrib,caterpillarCost] using h

/-- An incoming link attached on the left has mean charge at least 1/8
after accounting for changes in the original paid mass. -/
theorem left_charge (hr : CaterpillarRows k f g) (s : ℕ → Choice) :
    (∑ i ∈ range (k+1), p i) + ((H k s).card : ℝ) / 8 ≤
      caterpillarCost k f g + ∑ j ∈ H k s, (1 - (f j + g j))/2 := by
  have hs : H k s ⊆ range k := (filter_subset _ _).trans (erase_subset _ _)
  have he := subset_charge hr _ hs
  have hc : ∑ j ∈ H k s, ((1 - (f j + g j))/2 + excess f g j*(1/2)) ≥
      ∑ _j ∈ H k s, (1:ℝ)/8 := by
    apply sum_le_sum
    intro j hj
    have hj0 := (mem_erase.mp (mem_filter.mp hj).1).1
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    unfold excess
    linarith only [(p_bounds i).1,p_succ i]
  rw [sum_add_distrib,← sum_mul,sum_const,nsmul_eq_mul] at hc
  linarith only [hc,he]


/-- The two paid incidences at a given corner. Edge c is opposite c. -/
noncomputable def degree (x : Fin 3 → ℝ) (c : Fin 3) : ℝ := x (c+1) + x (c+2)

def TriangleRows (x : Fin 3 → ℝ) (port : Fin 3) (z : ℝ) : Prop :=
  z ≤ degree x port ∧ ∀ c, c ≠ port → 1 ≤ degree x c

theorem triangle_lower {x : Fin 3 → ℝ} {port : Fin 3} {z : ℝ}
    (h : TriangleRows x port z) :
    (2+z)/2 ≤ ∑ c, x c := by
  obtain ⟨h0,h1⟩ := h
  have hh := h1 (port+1) (by intro a; have := add_left_cancel (a.trans (add_zero port).symm); contradiction)
  have hi := h1 (port+2) (by intro a; have := add_left_cancel (a.trans (add_zero port).symm); contradiction)
  have hs : degree x port + degree x (port+1) + degree x (port+2) =
      2 * ∑ c, x c := by
    have hc : port = 0 ∨ port = 1 ∨ port = 2 := by omega
    rcases hc with rfl | rfl | rfl
    · change x 1 + x 2 + (x 2 + x 0) + (x 0 + x 1) = 2 * (x 0 + (x 1 + (x 2 + 0)))
      ring
    · change x 2 + x 0 + (x 0 + x 1) + (x 1 + x 2) = 2 * (x 0 + (x 1 + (x 2 + 0)))
      ring
    · change x 0 + x 1 + (x 1 + x 2) + (x 2 + x 0) = 2 * (x 0 + (x 1 + (x 2 + 0)))
      ring
  linarith only [hs,h0,hh,hi]

/-- At the chosen port, the left cut requires two minus the preceding
outgoing mass. For a saving attachment its singleton bound can be
discarded. Both remaining outer ports still need one unit. -/
noncomputable def demand (a : Choice) (q : ℝ) (t : Fin 3) : ℝ :=
  if t = a.slot then
    (if a.left then 2-q else if a.save then 0 else 1)
  else 1

abbrev Table := Fin 3 → Fin 3 → ℝ

def SiteRows (a : Choice) (q : ℝ) (x : Table) : Prop :=
  ∀ t, a.present t → TriangleRows (x t) a.port (demand a q t)

noncomputable def siteCost (a : Choice) (x : Table) : ℝ :=
  ∑ t, if a.present t then ∑ c, x t c else 0

/-- All twelve placements, including the three possible direct shortcuts. -/
theorem site_lower {a : Choice} {q : ℝ} {x : Table} (h : SiteRows a q x) :
    9/2 - (if a.drop then 3 else 0) + (if a.left then (1-q)/2 else 0) -
      (if a.save then 1/2 else 0) ≤ siteCost a x := by
  let v (t : Fin 3) := if a.present t then (2 + demand a q t)/2 else 0
  have hm : ∑ t, v t ≤ siteCost a x := by
    unfold siteCost
    apply sum_le_sum
    intro t _
    unfold v
    split
    · next ht => exact triangle_lower (h t ht)
    · exact le_rfl
  refine le_trans ?_ hm
  change _ ≤ v 0 + (v 1 + (v 2 + 0))
  rcases a with ⟨d,c⟩ | ⟨d,c⟩ <;> cases d <;>
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [v,Choice.present,Choice.left,Choice.save,Choice.drop,Choice.slot,demand] <;> linarith

end MAP.Attachment
