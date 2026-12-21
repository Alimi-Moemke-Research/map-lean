/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.UniformHalf
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rounding half-links at two distinct prices

At a given threshold one may keep all cheaper links and apply even
rounding to the others. This saves at least the threshold times one
third of the number of eligible half-links. Combining the two thresholds
gives a factor of 14/9 for prices one and two. The mandatory graph is
arbitrary, and the argument works at every even demand.
-/

@[expose] public section
namespace MAP.Half

open Finset EvenCuts Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) (x c : E → ℝ) {q : ℕ}

/-- One round of uniform rounding deletes at least a third of any specified
set of half-links. Every other positive label is kept. -/
theorem discard_from (hq : 2 ∣ q) (hx : G.UniformLP q x) (hh : HalfIntegral x)
    (S : Finset E) (hs : S ⊆ halves x) :
    ∃ R : Finset E, R ⊆ S ∧ S.card ≤ 3 * R.card ∧
      G.UniformFeasible q (ones x ∪ (halves x \ R)) := by
  let y (e : E) := if e ∈ halves x \ S then (1 : ℝ) else x e
  have hy : G.UniformLP q y := by
    constructor
    · intro e
      unfold y
      split
      · exact ⟨zero_le_one,le_rfl⟩
      · exact hx.1 e
    · intro T ht
      refine (hx.2 T ht).trans (add_le_add le_rfl (sum_le_sum fun e _ => ?_))
      unfold y
      split
      · exact (hx.1 e).2
      · exact le_rfl
  have hhy : HalfIntegral y := by
    intro e
    unfold y
    split
    · exact .inr (.inr rfl)
    · exact hh e
  have hsy : halves y = S := by
    ext e
    rw [mem_halves]
    by_cases he : e ∈ S
    · simp [y,he,(mem_halves x).mp (hs he)]
    · by_cases hf : e ∈ halves x
      · norm_num [y,he,(mem_halves x).mp hf]
      · simp only [y,mem_sdiff,false_and,ite_false,← mem_halves,hf,he]
  have huy : ones y = ones x ∪ (halves x \ S) := by
    ext e
    by_cases he : e ∈ halves x \ S <;> simp only [mem_union,mem_ones,y,he] <;> simp
  obtain ⟨D,P,hd,hu,hb,hc⟩ :=
    round_even (uniform_safe G y hy hhy) (by omega)
  rw [candidates_card,hsy] at hb
  let R := S.filter fun e => Sum.inr e ∈ D
  have hm : R.map Function.Embedding.inr = D := by
    ext i
    cases i with
    | inl f =>
      have hn : Sum.inl f ∉ D := fun he => free_not_candidate y f (hu ▸ mem_union_left P he)
      simp [hn]
    | inr e =>
      rw [← Function.Embedding.inr_apply,mem_map',Function.Embedding.inr_apply]
      have h : Sum.inr e ∈ D → e ∈ S := by
        intro he
        rw [← hsy,mem_halves]
        exact (paid_candidate y e).mp (show Sum.inr e ∈ candidates (weight (F := F) y)
          from hu ▸ mem_union_left P he)
      simp only [R,mem_filter,and_iff_right_of_imp h]
  have hcard := congrArg Finset.card hm
  rw [card_map] at hcard
  refine ⟨R,filter_subset _ _,by omega,?_⟩
  have hQ : purchase y D P = ones x ∪ (halves x \ R) := by
    ext e
    have h : Sum.inr e ∈ D ∨ Sum.inr e ∈ P ↔ e ∈ S := by
      rw [← mem_union,hu,paid_candidate,← mem_halves,hsy]
    have hn : Sum.inr e ∈ D → Sum.inr e ∉ P := fun he => disjoint_left.mp hd he
    have hse : e ∈ S → e ∈ halves x := fun he => hs he
    rw [mem_purchase y hd hu,huy,mem_union,mem_union,mem_sdiff,mem_sdiff]
    simp only [R,mem_filter]
    tauto
  rw [← hQ]
  intro T ht
  have h := hc T ht
  rw [cap_purchase G y hd hu] at h
  omega

/-- At threshold t the saving is at least t times the number of guaranteed
deletions, even if the remaining links have completely arbitrary prices. -/
theorem threshold_saving (hq : 2 ∣ q) (hx : G.UniformLP q x) (hh : HalfIntegral x)
    (S : Finset E) (hs : S ⊆ halves x) {t : ℝ} (ht : 0 ≤ t) (hprice : ∀ e ∈ S, t ≤ c e) :
    ∃ Q : Finset E, G.UniformFeasible q Q ∧
      (∑ e ∈ Q, c e) + t * ((S.card + 2) / 3 : ℕ) ≤
        (∑ e ∈ ones x, c e) + ∑ e ∈ halves x, c e := by
  obtain ⟨R,hr,hb,hf⟩ := discard_from G x hq hx hh S hs
  have hsub := hr.trans hs
  have hd : Disjoint (ones x) (halves x \ R) := by
    refine disjoint_left.mpr fun e he he' => ?_
    have h := (mem_ones x).mp he
    have h' := (mem_halves x).mp (mem_sdiff.mp he').1
    linarith only [h,h']
  have hcost : t * ((S.card + 2) / 3 : ℕ) ≤ ∑ e ∈ R, c e := by
    have hn : (S.card + 2) / 3 ≤ R.card := by omega
    calc
      _ ≤ t * R.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) ht
      _ = ∑ _e ∈ R, t := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun e he => hprice e (hr he)
  refine ⟨_,hf,?_⟩
  rw [sum_union hd,add_assoc]
  exact add_le_add le_rfl ((add_le_add le_rfl hcost).trans_eq (sum_sdiff hsub))

private theorem scaled_saving (hq : 2 ∣ q) (hx : G.UniformLP q x) (hh : HalfIntegral x)
    (S : Finset E) (hs : S ⊆ halves x) {t : ℝ} (ht : 0 ≤ t) (hprice : ∀ e ∈ S, t ≤ c e) :
    ∃ Q : Finset E, G.UniformFeasible q Q ∧
      t * S.card ≤ 3 * ((∑ e ∈ ones x, c e) + (∑ e ∈ halves x, c e) - ∑ e ∈ Q, c e) := by
  obtain ⟨Q,hf,hb⟩ := threshold_saving G x c hq hx hh S hs ht hprice
  have hn : (S.card : ℝ) ≤ 3 * (((S.card + 2) / 3 : ℕ) : ℝ) := by
    exact_mod_cast (show S.card ≤ 3 * ((S.card + 2) / 3) by omega)
  exact ⟨Q,hf,by linarith only [hb,mul_le_mul_of_nonneg_left hn ht]⟩

/-- Rounding at two prices. The cost of the unit links is carried through
unchanged. Only the half-links have to respect the two-price condition. -/
theorem two_prices (hq : 2 ∣ q) (hx : G.UniformLP q x) (hh : HalfIntegral x)
    {lo hi : ℝ} (hl : 0 ≤ lo) (hle : lo ≤ hi)
    (hprice : ∀ e ∈ halves x, c e = lo ∨ c e = hi) :
    ∃ Q : Finset E, G.UniformFeasible q Q ∧
      3 * (2 * hi - lo) * ((∑ e ∈ Q, c e) - ∑ e ∈ ones x, c e) ≤
        (5 * hi - 3 * lo) * ∑ e ∈ halves x, c e := by
  let H := (halves x).filter fun e => c e = hi
  have hw : (∑ e ∈ halves x, c e) =
      lo * (halves x).card + (hi - lo) * H.card := by
    calc
      _ = ∑ e ∈ halves x, (lo + if c e = hi then hi - lo else 0) := by
        refine sum_congr rfl fun e he => ?_
        split
        · next h => rw [h]; ring
        · next h => rw [(hprice e he).resolve_right h,add_zero]
      _ = _ := by
        rw [sum_add_distrib,← sum_filter]
        simp only [H,sum_const,nsmul_eq_mul]
        ring
  obtain ⟨Q₁,hf₁,hb₁⟩ := scaled_saving G x c hq hx hh (halves x) (Subset.refl _) hl
    (fun e he => (hprice e he).elim (fun h => le_of_eq h.symm) (fun h => h ▸ hle))
  have hh0 := hl.trans hle
  obtain ⟨Q₂,hf₂,hb₂⟩ := scaled_saving G x c hq hx hh H (filter_subset _ _) hh0
    (fun _ he => le_of_eq (mem_filter.mp he).2.symm)
  obtain ⟨Q,hf,h₁,h₂⟩ : ∃ Q, G.UniformFeasible q Q ∧
      (∑ e ∈ Q, c e) ≤ ∑ e ∈ Q₁, c e ∧ (∑ e ∈ Q, c e) ≤ ∑ e ∈ Q₂, c e := by
    rcases le_total (∑ e ∈ Q₁, c e) (∑ e ∈ Q₂, c e) with h | h
    · exact ⟨Q₁,hf₁,le_rfl,h⟩
    · exact ⟨Q₂,hf₂,h,le_rfl⟩
  let d := (∑ e ∈ ones x, c e) + (∑ e ∈ halves x, c e) - ∑ e ∈ Q, c e
  have hlb : lo * (halves x).card ≤ 3 * d := by unfold d; linarith only [hb₁,h₁]
  have hhb : hi * H.card ≤ 3 * d := by unfold d; linarith only [hb₂,h₂]
  refine ⟨Q,hf,?_⟩
  have h₃ := mul_le_mul_of_nonneg_left hlb hh0
  have h₄ := mul_le_mul_of_nonneg_left hhb (sub_nonneg.mpr hle)
  unfold d at h₃ h₄
  linarith only [h₃,h₄,congrArg (hi * ·) hw]

/-- At prices one and two, rounding spends at most seven ninths of the
total price of the half-links, and hence at most 14/9 of their LP cost. -/
theorem one_two_prices (hq : 2 ∣ q) (hx : G.UniformLP q x) (hh : HalfIntegral x)
    (hprice : ∀ e ∈ halves x, c e = 1 ∨ c e = 2) :
    ∃ Q : Finset E, G.UniformFeasible q Q ∧
      (∑ e ∈ Q, c e) ≤ (∑ e ∈ ones x, c e) + 7 / 9 * ∑ e ∈ halves x, c e := by
  obtain ⟨Q,hf,hb⟩ := two_prices G x c hq hx hh zero_le_one (by norm_num) hprice
  exact ⟨Q,hf,by linarith only [hb]⟩

/-- The factor 14/9 at demand two, for every supplied half-integral
solution having half-link prices one and two and nonnegative unit prices. -/
theorem one_two_factor (hx : G.LPFeasible x) (hh : HalfIntegral x)
    (hu : ∀ e ∈ ones x, 0 ≤ c e)
    (hprice : ∀ e ∈ halves x, c e = 1 ∨ c e = 2) :
    ∃ Q : Finset E, G.Feasible Q ∧
      (∑ e ∈ Q, c e) ≤ 14 / 9 * ∑ e, c e * x e := by
  obtain ⟨Q,hf,hb⟩ := one_two_prices G x c (dvd_refl 2) ((G.uniformLP_two x).mpr hx) hh hprice
  have hw : (∑ e, c e * x e) =
      (∑ e ∈ ones x, c e) + (∑ e ∈ halves x, c e) / 2 := by
    unfold ones halves
    rw [sum_filter,sum_filter,div_eq_mul_inv,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rcases hh e with h|h|h <;> norm_num [h]
  refine ⟨Q,hf,?_⟩
  linarith only [hw,hb,sum_nonneg hu]

end MAP.Half
