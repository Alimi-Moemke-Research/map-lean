/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.IntervalRuns
public import MAP.IntervalOrder
public import MAP.IntervalSaving
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Polynomial-time prefix rounding for prices in an interval

Among all eligible sets of a given cardinality a price prefix has
maximum total price. The algorithm tries each prefix once and keeps
a run of maximum saving. A common positive scaling of the encoded
prices leaves both comparisons unchanged. Neither the interval nor
the analysis parameter j needs to be supplied to the algorithm.
-/

@[expose] public section
namespace MAP.Backend

open Finset WCut Cslib.Complexity Turing.MultiTapeTM

theorem selection_intervalPrefix (t : Table) (H Z : List ℕ) (W : Weights) (i : ℕ) :
    selection t (intervalPrefix H Z W i) =
      (selection t H \ selection t Z).filter fun e =>
        lookupW W i < lookupW W e.val.1 ∨
        (lookupW W i = lookupW W e.val.1 ∧ e.val.1 ≤ i) := by
  ext e
  rw [← selection_available,intervalPrefix,mem_selection,List.mem_filter,
    decide_eq_true_eq,mem_filter,mem_selection]

variable (I : Input) (h : Valid I) (O H Z : List ℕ) (W : Weights) (q : ℕ)
    (x c : Entry I.2.2 → ℝ)

theorem interval_subsets (ht : selection I.2.2 H = Half.halves x)
    {A : List ℕ} (hm : A ∈ intervalSets (((I,O,H),q),Z,W)) :
    selection I.2.2 A ⊆ Half.halves x \ selection I.2.2 Z := by
  rw [← ht]
  change A ∈ available H Z :: (I.2.2.map Prod.fst).map (intervalPrefix H Z W) at hm
  rcases List.mem_cons.mp hm with rfl|hm
  · exact (selection_available _ _ _).le
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  rw [selection_intervalPrefix]
  exact filter_subset _ _

include h in
theorem interval_prefix_exists (ht : selection I.2.2 H = Half.halves x)
    {T : Finset (Entry I.2.2)} (hsub : T ⊆ Half.halves x \ selection I.2.2 Z)
    (hne : T.Nonempty) :
    ∃ A ∈ intervalSets (((I,O,H),q),Z,W), (selection I.2.2 A).card = T.card ∧
      (∑ e ∈ T, (lookupW W e.val.1 : ℝ)) ≤
      ∑ e ∈ selection I.2.2 A, (lookupW W e.val.1 : ℝ) := by
  obtain ⟨p,_,hp⟩ := prefix_dominates _ T (fun e => lookupW W e.val.1)
    (fun e => e.val.1) (key_injective h.2) hsub hne
  refine ⟨intervalPrefix H Z W p.val.1,?_,?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p.val.1,key_mem p,rfl⟩)
  · rw [selection_intervalPrefix,ht]
    exact hp

include h in
theorem interval_best (hq : 2 ∣ q) (hx : (network I h).UniformLP q x)
    (hh : Half.HalfIntegral x) (ho : selection I.2.2 O = Half.ones x)
    (ht : selection I.2.2 H = Half.halves x) {d : ℝ} (hd : 0 < d)
    (hc : ∀ e ∈ Half.halves x \ selection I.2.2 Z, d * c e = (lookupW W e.val.1 : ℝ)) :
    let S := Half.halves x \ selection I.2.2 Z
    let ys := roundInterval (((I,O,H),q),Z,W)
    PriceOK I h x Z q ys ∧ removed I H ys ⊆ S ∧
    ∀ T ⊆ S, T.Nonempty → ∃ A ⊆ S, A.card = T.card ∧
      (∑ e ∈ T, c e) ≤ (∑ e ∈ A, c e) ∧ ∃ U ⊆ A, A.card ≤ 3 * U.card ∧
      (∑ e ∈ U, c e) ≤ ∑ e ∈ removed I H ys, c e := by
  let S := Half.halves x \ selection I.2.2 Z
  let job : IntervalInput := (((I,O,H),q),Z,W)
  let ys := roundInterval job
  have hr (A : List ℕ) (hm : A ∈ intervalSets job) :
      PriceOK I h x Z q (intervalRun job A) ∧
      removed I H (intervalRun job A) ⊆ selection I.2.2 A ∧
      (selection I.2.2 A).card ≤ 3 * (removed I H (intervalRun job A)).card :=
    price_run I h O H Z A q x hq hx hh ho ht (interval_subsets I O H Z W q x ht hm)
  obtain ⟨⟨B,hB,he⟩,hbest⟩ := interval_spec job
  have hy : PriceOK I h x Z q ys ∧ removed I H ys ⊆ S := by
    unfold ys
    rw [he]
    exact ⟨(hr B hB).1,Subset.trans (hr B hB).2.1 (interval_subsets I O H Z W q x ht hB)⟩
  have hsum (A : Finset (Entry I.2.2)) (hA : A ⊆ S) :
      (∑ e ∈ A, (lookupW W e.val.1 : ℝ)) = d * ∑ e ∈ A, c e := by
    rw [mul_sum]
    exact sum_congr rfl fun e he => (hc e (hA he)).symm
  have hsaved (t : List ℕ) (hs : removed I H t ⊆ S) :
      (savedW I H t W : ℝ) = d * ∑ e ∈ removed I H t, c e := by
    rw [mul_sum]
    exact savedW_eq I h H t W (fun e => d * c e) (fun e he => hc e (hs he))
  refine ⟨hy.1,hy.2,?_⟩
  intro T hT hn
  obtain ⟨A,hm,heq,hle⟩ := interval_prefix_exists I h O H Z W q x ht hT hn
  have ha := interval_subsets I O H Z W q x ht hm
  obtain ⟨_,hu,hcard⟩ := hr A hm
  rw [hsum _ hT,hsum _ ha] at hle
  refine ⟨_,ha,heq,(mul_le_mul_iff_right₀ hd).mp hle,_,hu,hcard,?_⟩
  have hmax : (savedW I H (intervalRun job A) W : ℝ) ≤ savedW I H ys W :=
    (Nat.cast_le (α := ℝ)).mpr (hbest A hm)
  rw [hsaved _ (Subset.trans hu ha),hsaved ys hy.2] at hmax
  exact (mul_le_mul_iff_right₀ hd).mp hmax

/-- All positive half-link prices lie in [a, Ra]. The same output works
for every j, including when there are no positive-price half-links. -/
theorem interval_prices_polytime :
    ComputableInPolyTime roundInterval encIntervalInput encNames ∧
    ∀ (I : Input) (h : Valid I) (O H Z : List ℕ) (W : Weights) (q : ℕ)
      (x c : Entry I.2.2 → ℝ) (d a R : ℝ),
      0 < d → 0 < a → 1 ≤ R → 2 ∣ q → (network I h).UniformLP q x →
      Half.HalfIntegral x → selection I.2.2 O = Half.ones x →
      selection I.2.2 H = Half.halves x → (∀ e ∈ selection I.2.2 Z, c e = 0) →
      (∀ e ∈ Half.halves x \ selection I.2.2 Z, d * c e = (lookupW W e.val.1 : ℝ)) →
      (∀ e ∈ Half.halves x \ selection I.2.2 Z, a ≤ c e ∧ c e ≤ R * a) →
      let ys := roundInterval (((I,O,H),q),Z,W)
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).UniformFeasible q (selection I.2.2 ys) ∧
      Half.ones x ∪ selection I.2.2 Z ⊆ selection I.2.2 ys ∧
      ∀ j : ℕ, (∑ e ∈ Half.halves x, c e) ≤ (j + 3 * R * (2/3)^j) *
        ((∑ e ∈ Half.ones x, c e) + (∑ e ∈ Half.halves x, c e) -
          ∑ e ∈ selection I.2.2 ys, c e) := by
  refine ⟨interval_polytime,?_⟩
  intro I h O H Z W q x c d a R hd ha hr hq hx hh ho ht hz hc hp
  let S := Half.halves x \ selection I.2.2 Z
  let ys := roundInterval (((I,O,H),q),Z,W)
  obtain ⟨hok,hs,hstep⟩ := interval_best I h O H Z W q x c hq hx hh ho ht hd hc
  have hsum : (∑ e ∈ S, c e) = ∑ e ∈ Half.halves x, c e := by
    refine sum_subset sdiff_subset fun e he hn => hz e ?_
    exact by_contra fun he' => hn (mem_sdiff.mpr ⟨he,he'⟩)
  have heq : (∑ e ∈ Half.ones x, c e) + (∑ e ∈ Half.halves x, c e) -
      (∑ e ∈ selection I.2.2 ys, c e) = ∑ e ∈ removed I H ys, c e := by
    rw [price_cost I h H Z ys q x c ht hz hok hs,← hsum]
    exact add_sub_add_left_eq_sub _ _ _ |>.trans (sub_sub_cancel _ _)
  have hpos : 0 ≤ ∑ e ∈ removed I H ys, c e :=
    sum_nonneg fun e he => ha.le.trans (hp e (hs he)).1
  refine ⟨hok.1,hok.2.1,hok.2.2.1,hok.2.2.2.1,fun j => ?_⟩
  rw [heq,← hsum]
  exact Half.interval_saving S c ha hr hpos hp hstep j

/-- At price ratio two, the choice j = 2 gives the factor 11/7. -/
theorem interval_two_polytime :
    ComputableInPolyTime roundInterval encIntervalInput encNames ∧
    ∀ (I : Input) (h : Valid I) (O H Z : List ℕ) (W : Weights) (q : ℕ)
      (x c : Entry I.2.2 → ℝ) (d a : ℝ),
      0 < d → 0 < a → 2 ∣ q → (network I h).UniformLP q x → Half.HalfIntegral x →
      selection I.2.2 O = Half.ones x → selection I.2.2 H = Half.halves x →
      (∀ e ∈ Half.ones x, 0 ≤ c e) → (∀ e ∈ selection I.2.2 Z, c e = 0) →
      (∀ e ∈ Half.halves x \ selection I.2.2 Z, d * c e = (lookupW W e.val.1 : ℝ)) →
      (∀ e ∈ Half.halves x \ selection I.2.2 Z, a ≤ c e ∧ c e ≤ 2 * a) →
      let ys := roundInterval (((I,O,H),q),Z,W)
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).UniformFeasible q (selection I.2.2 ys) ∧
      (∑ e ∈ selection I.2.2 ys, c e) ≤ 11/7 * ∑ e, c e * x e := by
  refine ⟨interval_polytime,?_⟩
  intro I h O H Z W q x c d a hd ha hq hx hh ho ht hu hz hc hp
  obtain ⟨hn,hk,hf,_,hs⟩ := interval_prices_polytime.2 I h O H Z W q x c d a 2 hd ha
    (by norm_num) hq hx hh ho ht hz hc hp
  have hw : (∑ e, c e * x e) =
      (∑ e ∈ Half.ones x, c e) + (∑ e ∈ Half.halves x, c e) / 2 := by
    unfold Half.ones Half.halves
    rw [sum_filter,sum_filter,div_eq_mul_inv,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rcases hh e with h|h|h <;> norm_num [h]
  refine ⟨hn,hk,hf,?_⟩
  have hs' := hs 2
  rw [Nat.cast_ofNat] at hs'
  linarith only [hw,hs',sum_nonneg hu]

end MAP.Backend
