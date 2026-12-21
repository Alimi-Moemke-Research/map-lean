/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Recurrence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two cut rows of the caterpillar

Subtract the cost of the tight solution from each prefix cost.
Averaging the two new rows shows that the next difference is at least
half the preceding one. Thus equality at the end forces equality
throughout. For a binary solution, a zero total at one index requires
both preceding links to have value one.
-/

@[expose] public section
namespace MAP.Lower

open Finset

/-- The leaf and backbone inequalities, with a zero padding entry at k. -/
def CaterpillarRows (k : ℕ) (f g : ℕ → ℝ) : Prop :=
  g k = 0 ∧ 1 ≤ f 0 + g 0 ∧ ∀ i < k,
    1 ≤ f i + (f (i + 1) + g (i + 1)) ∧ 1 ≤ g i + (f (i + 1) + g (i + 1))

noncomputable def caterpillarCost (k : ℕ) (f g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (k + 1), (f i + g i)

/-- The last link f carries the entire mass at k. -/
noncomputable def optimalF (k i : ℕ) : ℝ := if i < k then p i / 2 else p i

noncomputable def optimalG (k i : ℕ) : ℝ := if i < k then p i / 2 else 0

theorem optimal_sum (k i : ℕ) : optimalF k i + optimalG k i = p i := by
  unfold optimalF optimalG
  split <;> ring

theorem optimal_bounds (k i : ℕ) :
    (0 ≤ optimalF k i ∧ optimalF k i ≤ 1) ∧ (0 ≤ optimalG k i ∧ optimalG k i ≤ 1) := by
  unfold optimalF optimalG
  split <;> constructor <;> constructor <;> linarith [p_pos i,p_le_one i]

theorem optimal_rows (k : ℕ) : CaterpillarRows k (optimalF k) (optimalG k) := by
  refine ⟨by simp [optimalG],by rw [optimal_sum,p_zero],?_⟩
  intro i hi
  rw [optimal_sum,p_succ,optimalF,optimalG,ite_eq_left hi,ite_eq_left hi]
  constructor <;> linarith

theorem optimal_cost (k : ℕ) :
    caterpillarCost k (optimalF k) (optimalG k) = ∑ i ∈ range (k + 1), p i := by
  simp only [caterpillarCost,optimal_sum]

variable {k : ℕ} {f g : ℕ → ℝ}

private noncomputable def gap (n : ℕ) (f g : ℕ → ℝ) : ℝ :=
  caterpillarCost n f g - ∑ i ∈ range (n + 1), p i

private theorem prefix_bounds (h0 : 1 ≤ f 0 + g 0)
    (hs : ∀ i < k, 1 ≤ f i + (f (i + 1) + g (i + 1)) ∧
                   1 ≤ g i + (f (i + 1) + g (i + 1))) :
    0 ≤ gap k f g ∧ f k + g k - p k ≤ gap k f g ∧
      (gap k f g = 0 → ∀ i ≤ k, f i + g i = p i) := by
  induction k with
  | zero =>
    have he : gap 0 f g = f 0 + g 0 - p 0 := by simp [gap,caterpillarCost]
    rw [he]
    refine ⟨by linarith [p_zero],le_rfl,?_⟩
    intro hz i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact sub_eq_zero.mp hz
  | succ k ih =>
    obtain ⟨hn,hd,hu⟩ := ih (fun i hi => hs i (by omega))
    have step : gap (k + 1) f g = gap k f g + (f (k + 1) + g (k + 1) - p (k + 1)) := by
      unfold gap caterpillarCost
      rw [sum_range_succ _ (k + 1),sum_range_succ _ (k + 1)]
      ring
    obtain ⟨hf,hg⟩ := hs k (Nat.lt_succ_self _)
    have half : gap k f g ≤ 2 * gap (k + 1) f g := by
      linarith only [step,hd,hf,hg,p_succ k]
    refine ⟨by linarith only [half,hn],by linarith only [step,hn],?_⟩
    intro hz i hi
    have hz' : gap k f g = 0 := by linarith only [hz,half,hn]
    by_cases he : i = k + 1
    · subst i
      linarith only [hz,hz',step]
    exact hu hz' i (by omega)

/-- The fractional lower bound only requires the cut rows. -/
theorem CaterpillarRows.fractional_lower (h : CaterpillarRows k f g) :
    (∑ i ∈ range (k + 1), p i) ≤ caterpillarCost k f g :=
  sub_nonneg.mp (prefix_bounds h.2.1 h.2.2).1

/-- Equality in the objective fixes every coordinate of the finite instance. -/
theorem CaterpillarRows.fractional_unique (h : CaterpillarRows k f g)
    (hc : caterpillarCost k f g ≤ ∑ i ∈ range (k + 1), p i) (i : ℕ) (hi : i ≤ k) :
    f i = optimalF k i ∧ g i = optimalG k i := by
  have hz : gap k f g = 0 := sub_eq_zero.mpr (le_antisymm hc h.fractional_lower)
  have he := (prefix_bounds h.2.1 h.2.2).2.2 hz
  rcases hi.eq_or_lt with h' | h'
  · subst i
    simp only [optimalF,optimalG,lt_self_iff_false,ite_false,h.1,and_true]
    linarith only [he k le_rfl,h.1]
  · obtain ⟨hf,hg⟩ := h.2.2 i h'
    rw [optimalF,optimalG,ite_eq_left h',ite_eq_left h']
    constructor <;> linarith only [hf,hg,he i hi,he (i + 1) h',p_succ i]

/-- A binary choice for all the links of the finite caterpillar. -/
def CaterpillarBinary (k : ℕ) (f g : ℕ → ℝ) : Prop :=
  ∀ i ≤ k, (f i = 0 ∨ f i = 1) ∧ (g i = 0 ∨ g i = 1)

private theorem binary_prefix (h0 : 1 ≤ f 0 + g 0)
    (hs : ∀ i < k, 1 ≤ f i + (f (i + 1) + g (i + 1)) ∧
                   1 ≤ g i + (f (i + 1) + g (i + 1)))
    (hb : CaterpillarBinary k f g) :
    (k : ℝ) + 1 ≤ caterpillarCost k f g ∧
    (k : ℝ) + (f k + g k) ≤ caterpillarCost k f g := by
  induction k with
  | zero => simpa [caterpillarCost] using h0
  | succ k ih =>
    obtain ⟨hl,hr⟩ := ih (fun i hi => hs i (by omega)) (fun i hi => hb i (by omega))
    have step : caterpillarCost (k + 1) f g =
        caterpillarCost k f g + (f (k + 1) + g (k + 1)) := sum_range_succ _ _
    rw [step,Nat.cast_succ]
    refine ⟨?_,by linarith only [hl]⟩
    obtain ⟨hf,hg⟩ := hs k (Nat.lt_succ_self _)
    obtain ⟨hf',hg'⟩ := hb k (Nat.le_succ _)
    rcases hf' with he | he
    · linarith only [hl,hf,he]
    rcases hg' with he' | he'
    · linarith only [hl,hg,he']
    have hn : 0 ≤ f (k + 1) + g (k + 1) := by
      obtain ⟨ha,hb⟩ := hb (k + 1) le_rfl
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> norm_num [ha,hb]
    linarith only [hr,he,he',hn]

theorem CaterpillarRows.integral_lower (h : CaterpillarRows k f g)
    (hb : CaterpillarBinary k f g) : (k : ℝ) + 1 ≤ caterpillarCost k f g :=
  (binary_prefix h.2.1 h.2.2 hb).1

/-- Buying all f links attains the integral bound. -/
theorem integral_attained (k : ℕ) :
    CaterpillarRows k (fun _ => 1) (fun _ => 0) ∧
    CaterpillarBinary k (fun _ => 1) (fun _ => 0) ∧
    caterpillarCost k (fun _ => 1) (fun _ => 0) = (k : ℝ) + 1 := by
  simp [CaterpillarRows,CaterpillarBinary,caterpillarCost]

/-- The fractional optimum of the box-constrained two-row system. -/
theorem fractional_optimum (k : ℕ) :
    IsLeast {c : ℝ | ∃ f g, CaterpillarRows k f g ∧
        (∀ i ≤ k, (0 ≤ f i ∧ f i ≤ 1) ∧ (0 ≤ g i ∧ g i ≤ 1)) ∧
        caterpillarCost k f g = c}
      (∑ i ∈ range (k + 1), p i) := by
  refine ⟨⟨optimalF k,optimalG k,optimal_rows k,fun i _ => optimal_bounds k i,
    optimal_cost k⟩,?_⟩
  rintro c ⟨f,g,h,_,rfl⟩
  exact h.fractional_lower

/-- The integral optimum of the same two-row system. -/
theorem integral_optimum (k : ℕ) :
    IsLeast {c : ℝ | ∃ f g, CaterpillarRows k f g ∧ CaterpillarBinary k f g ∧
        caterpillarCost k f g = c} ((k : ℝ) + 1) := by
  refine ⟨⟨_,_,integral_attained k⟩,?_⟩
  rintro c ⟨f,g,h,hb,rfl⟩
  exact h.integral_lower hb

end MAP.Lower
