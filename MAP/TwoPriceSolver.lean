/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.UniformSolver
public import MAP.TwoPriceSavings
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Polynomial-time two-price rounding

The two runs allow deletion from all positive-price half-links and from the
expensive half-links, respectively. All unit and zero-price links are kept.
We count savings by scanning the paid table, so repeated keys in the input
lists do not affect the comparison. Both prices and the demand use binary
encoding.
-/

@[expose] public section
namespace MAP.Backend

open Finset Cslib.Complexity Turing.MultiTapeTM

/-- After the uniform input come the zero-price and expensive key lists,
then the two positive prices in increasing order. -/
abbrev TwoPriceInput := UniformInput × (List ℕ × List ℕ) × (ℕ × ℕ)
abbrev encTwoPriceInput := encProd encUniformInput (encProd encHalfState (encProd encNat encNat))

def available (H A : List ℕ) : List ℕ := H.filter fun i => decide (i ∉ A)

def priceInput (I : Input) (O H Z A : List ℕ) (q : ℕ) : UniformInput :=
  ((I,O ++ Z ++ available H A,A),q)

def saved (I : Input) (H B ys : List ℕ) (a b : ℕ) : ℕ :=
  (((I.2.2.map Prod.fst).filter fun i => decide (i ∈ H ∧ i ∉ ys)).map
    fun i => if i ∈ B then b else a).sum

def choosePrice (d : TwoPriceInput) (l r : List ℕ) : List ℕ :=
  if saved d.1.1.1 d.1.1.2.2 d.2.1.2 r d.2.2.1 d.2.2.2 ≤
     saved d.1.1.1 d.1.1.2.2 d.2.1.2 l d.2.2.1 d.2.2.2 then l else r

def lowJob (d : TwoPriceInput) : UniformInput :=
  priceInput d.1.1.1 d.1.1.2.1 d.1.1.2.2 d.2.1.1 (available d.1.1.2.2 d.2.1.1) d.1.2

def highJob (d : TwoPriceInput) : UniformInput :=
  priceInput d.1.1.1 d.1.1.2.1 d.1.1.2.2 d.2.1.1 d.2.1.2 d.1.2

def roundTwoPrices (d : TwoPriceInput) : List ℕ :=
  choosePrice d (roundUniform (lowJob d)) (roundUniform (highJob d))

theorem lowJob_polytime :
    ComputableInPolyTime lowJob encTwoPriceInput encUniformInput := by
  unfold lowJob priceInput available
  fun_prop

theorem highJob_polytime :
    ComputableInPolyTime highJob encTwoPriceInput encUniformInput := by
  unfold highJob priceInput available
  fun_prop

theorem choosePrice_polytime :
    ComputableInPolyTime (fun p : TwoPriceInput × HalfState => choosePrice p.1 p.2.1 p.2.2)
      (encProd encTwoPriceInput encHalfState) encNames := by
  unfold choosePrice saved
  fun_prop

theorem roundTwoPrices_polytime :
    ComputableInPolyTime roundTwoPrices encTwoPriceInput encNames := by
  exact choosePrice_polytime.comp ((ComputableInPolyTime.id' (encIn := encTwoPriceInput)).prod
    ((roundUniform_polytime.comp lowJob_polytime).prod (roundUniform_polytime.comp highJob_polytime)))

theorem selection_available (t : Table) (H A : List ℕ) :
    selection t (available H A) = selection t H \ selection t A := by
  ext e
  simp [available]

/-- The savings from a run come only from the half-links absent from its output. -/
def removed (I : Input) (H ys : List ℕ) : Finset (Entry I.2.2) :=
  selection I.2.2 H \ selection I.2.2 ys

def PriceOK (I : Input) (h : Valid I) (x : Entry I.2.2 → ℝ)
    (Z : List ℕ) (q : ℕ) (ys : List ℕ) : Prop :=
  ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
  (network I h).UniformFeasible q (selection I.2.2 ys) ∧
  Half.ones x ∪ selection I.2.2 Z ⊆ selection I.2.2 ys ∧
  selection I.2.2 ys ⊆ (Half.ones x ∪ selection I.2.2 Z) ∪ Half.halves x

theorem price_run (I : Input) (h : Valid I) (O H Z A : List ℕ) (q : ℕ)
    (x : Entry I.2.2 → ℝ) (hq : 2 ∣ q) (hx : (network I h).UniformLP q x)
    (hh : Half.HalfIntegral x) (ho : selection I.2.2 O = Half.ones x)
    (ht : selection I.2.2 H = Half.halves x)
    (hA : selection I.2.2 A ⊆ Half.halves x \ selection I.2.2 Z) :
    let ys := roundUniform (priceInput I O H Z A q)
    PriceOK I h x Z q ys ∧ removed I H ys ⊆ selection I.2.2 A ∧
    (selection I.2.2 A).card ≤ 3 * (removed I H ys).card := by
  let M := (Half.ones x ∪ selection I.2.2 Z) ∪ (Half.halves x \ selection I.2.2 A)
  let y (e : Entry I.2.2) := if e ∈ M then (1 : ℝ) else x e
  have hd : Disjoint M (selection I.2.2 A) := by
    refine disjoint_left.mpr fun e he ha => ?_
    obtain ⟨hhalf,hz⟩ := mem_sdiff.mp (hA ha)
    rcases mem_union.mp he with hm | hm
    · rcases mem_union.mp hm with hm | hm
      · have hv := (Half.mem_ones x).mp hm
        have hv' := (Half.mem_halves x).mp hhalf
        linarith
      · exact hz hm
    · exact (mem_sdiff.mp hm).2 ha
  have hy : (network I h).UniformLP q y := by
    constructor
    · intro e
      unfold y
      split
      · exact ⟨zero_le_one,le_rfl⟩
      · exact hx.1 e
    · intro T ht'
      refine (hx.2 T ht').trans (add_le_add le_rfl (sum_le_sum fun e _ => ?_))
      unfold y
      split
      · exact (hx.1 e).2
      · exact le_rfl
  have hhy : Half.HalfIntegral y := by
    intro e
    unfold y
    split
    · exact .inr (.inr rfl)
    · exact hh e
  have huy : Half.ones y = M := by
    ext e
    rw [Half.mem_ones]
    by_cases hm : e ∈ M
    · simp [y,hm]
    have hn : x e ≠ 1 :=
      fun he => hm (mem_union_left _ (mem_union_left _ ((Half.mem_ones x).mpr he)))
    simp [y,hm,hn]
  have hsy : Half.halves y = selection I.2.2 A := by
    ext e
    rw [Half.mem_halves]
    by_cases ha : e ∈ selection I.2.2 A
    · have hm : e ∉ M := fun he => disjoint_left.mp hd he ha
      have hv := (Half.mem_halves x).mp (mem_sdiff.mp (hA ha)).1
      simp [y,ha,hm,hv]
    by_cases hm : e ∈ M
    · norm_num [y,hm,ha]
    have hn : x e ≠ 1 / 2 :=
      fun he => hm (mem_union_right _ (mem_sdiff.mpr ⟨(Half.mem_halves x).mpr he,ha⟩))
    simp only [y,ha,hm,hn,ite_false]
  have heu : selection I.2.2 (O ++ Z ++ available H A) = Half.ones y := by
    rw [selection_append,selection_append,selection_available,ho,ht,huy]
  let ys := roundUniform (priceInput I O H Z A q)
  let Q := selection I.2.2 ys
  obtain ⟨hn,hk,hf,hb,_,hs,hm⟩ :=
    uniform_even_spec I h (O ++ Z ++ available H A) A q y hq hy hhy heu hsy.symm
  rw [huy,hsy,← selection_card h.2 hn hk] at hb
  rw [huy] at hm
  have hM : M ⊆ Q := hm
  have hQ : Q ⊆ M ∪ selection I.2.2 A := by
    intro e he
    rcases hhy e with h0 | hhalf | hone
    · exact ((hs e he).ne h0.symm).elim
    · exact mem_union_right _ (hsy ▸ (Half.mem_halves y).mpr hhalf)
    · exact mem_union_left _ (huy ▸ (Half.mem_ones y).mpr hone)
  have hD : removed I H ys ⊆ selection I.2.2 A := by
    intro e he
    obtain ⟨hh',hq'⟩ := mem_sdiff.mp he
    rw [ht] at hh'
    exact by_contra fun ha => hq' (hM (mem_union_right _ (mem_sdiff.mpr ⟨hh',ha⟩)))
  refine ⟨⟨hn,hk,hf,Subset.trans subset_union_left hM,?_⟩,hD,?_⟩
  · intro e he
    rcases mem_union.mp (hQ he) with hM' | ha
    · exact union_subset_union (Subset.refl _) sdiff_subset hM'
    · exact mem_union_right _ (mem_sdiff.mp (hA ha)).1
  · have heq : M ∪ (selection I.2.2 A \ removed I H ys) = Q := by
      refine Subset.antisymm (union_subset hM ?_) ?_
      · intro e he
        obtain ⟨ha,hn'⟩ := mem_sdiff.mp he
        have he' : e ∈ selection I.2.2 H := ht.symm ▸ (mem_sdiff.mp (hA ha)).1
        exact by_contra fun hq' => hn' (mem_sdiff.mpr ⟨he',hq'⟩)
      · intro e he
        rcases mem_union.mp (hQ he) with hm'|ha
        · exact mem_union_left _ hm'
        · exact mem_union_right _ (mem_sdiff.mpr ⟨ha,fun h' => (mem_sdiff.mp h').2 he⟩)
    change Q.card ≤ M.card + 2 * (selection I.2.2 A).card / 3 at hb
    rw [← heq,card_union_of_disjoint (hd.mono_right sdiff_subset),card_sdiff_of_subset hD] at hb
    change (selection I.2.2 A).card ≤ 3 * (removed I H ys).card
    omega

theorem saved_eq (I : Input) (h : Valid I) (H B ys : List ℕ)
    (a b : ℕ) (c : Entry I.2.2 → ℝ)
    (hc : ∀ e ∈ removed I H ys, c e = if e ∈ selection I.2.2 B then (b : ℝ) else a) :
    (saved I H B ys a b : ℝ) = ∑ e ∈ removed I H ys, c e := by
  let L := (I.2.2.map Prod.fst).filter fun i => decide (i ∈ H ∧ i ∉ ys)
  have hn : L.Nodup := h.2.1.filter _
  have hs : ∀ k ∈ L, k ∈ I.2.2.map Prod.fst := fun k hk => (List.mem_filter.mp hk).1
  have he : selection I.2.2 L = removed I H ys := by
    ext e
    simp [L,removed,key_mem e]
  change ((L.map fun i => if i ∈ B then b else a).sum : ℝ) = _
  rw [← List.sum_toFinset _ hn,← selection_image hs,he,sum_image (key_injective h.2).injOn,
    Nat.cast_sum]
  refine sum_congr rfl fun e he' => ?_
  by_cases hm : e.val.1 ∈ B <;> simp [hc _ he',hm]

theorem price_cost (I : Input) (h : Valid I) (H Z ys : List ℕ) (q : ℕ)
    (x c : Entry I.2.2 → ℝ) (ht : selection I.2.2 H = Half.halves x)
    (hz : ∀ e ∈ selection I.2.2 Z, c e = 0)
    (hok : PriceOK I h x Z q ys)
    (hd : removed I H ys ⊆ Half.halves x \ selection I.2.2 Z) :
    (∑ e ∈ selection I.2.2 ys, c e) = (∑ e ∈ Half.ones x, c e) +
      ((∑ e ∈ Half.halves x \ selection I.2.2 Z, c e) - ∑ e ∈ removed I H ys, c e) := by
  let U := Half.ones x ∪ selection I.2.2 Z
  let S := Half.halves x \ selection I.2.2 Z
  obtain ⟨_,_,_,hu,hs⟩ := hok
  have sum_u : (∑ e ∈ U, c e) = ∑ e ∈ Half.ones x, c e := by
    exact (sum_subset subset_union_left (fun e he hn => hz e ((mem_union.mp he).resolve_left hn))).symm
  have dis : Disjoint U S := by
    refine disjoint_left.mpr fun e he hs' => ?_
    obtain ⟨hh,hn⟩ := mem_sdiff.mp hs'
    have h1 := (Half.mem_ones x).mp ((mem_union.mp he).resolve_right hn)
    have h2 := (Half.mem_halves x).mp hh
    linarith
  have he : selection I.2.2 ys = U ∪ (S \ removed I H ys) := by
    ext e
    simp only [U,S,removed,ht,mem_union,mem_sdiff]
    have h₁ := @hu e
    have h₂ := @hs e
    simp only [mem_union] at h₁ h₂
    tauto
  rw [he,sum_union (dis.mono_right sdiff_subset),sum_u,sum_sdiff_eq_sub hd]

/-- For every even demand and every pair of positive prices, the chosen
output includes all unit and zero-price links. Costs on unit links can be
arbitrary since they cancel in the comparison. -/
theorem two_price_polytime :
    ComputableInPolyTime roundTwoPrices encTwoPriceInput encNames ∧
    ∀ (I : Input) (h : Valid I) (O H Z B : List ℕ) (q a b : ℕ) (x c : Entry I.2.2 → ℝ),
      2 ∣ q → 0 < a → a ≤ b → (network I h).UniformLP q x → Half.HalfIntegral x →
      selection I.2.2 O = Half.ones x → selection I.2.2 H = Half.halves x →
      (∀ e ∈ selection I.2.2 Z, c e = 0) →
      selection I.2.2 B ⊆ Half.halves x \ selection I.2.2 Z →
      (∀ e ∈ Half.halves x \ selection I.2.2 Z,
        c e = if e ∈ selection I.2.2 B then (b : ℝ) else a) →
      let ys := roundTwoPrices (((I,O,H),q),(Z,B),a,b)
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).UniformFeasible q (selection I.2.2 ys) ∧
      Half.ones x ∪ selection I.2.2 Z ⊆ selection I.2.2 ys ∧
      (∑ e ∈ selection I.2.2 ys, c e) ≤ (∑ e ∈ Half.ones x, c e) +
        (5 * (b : ℝ) - 3 * a) / (3 * (2 * b - a)) * (∑ e ∈ Half.halves x, c e) := by
  refine ⟨roundTwoPrices_polytime,?_⟩
  intro I h O H Z B q a b x c hq ha hab hx hh ho ht hz hB hc
  let S := Half.halves x \ selection I.2.2 Z
  let l := roundUniform (priceInput I O H Z (available H Z) q)
  let r := roundUniform (priceInput I O H Z B q)
  let ys := roundTwoPrices (((I,O,H),q),(Z,B),a,b)
  have he : selection I.2.2 (available H Z) = S := by rw [selection_available,ht]
  obtain ⟨hl,hdl,hn⟩ := price_run I h O H Z (available H Z) q x hq hx hh ho ht he.le
  obtain ⟨hr,hdr,hm⟩ := price_run I h O H Z B q x hq hx hh ho ht hB
  rw [he] at hdl hn
  have hy : PriceOK I h x Z q ys ∧ removed I H ys ⊆ S ∧
      saved I H B l a b ≤ saved I H B ys a b ∧ saved I H B r a b ≤ saved I H B ys a b := by
    have hc' : ys = if saved I H B r a b ≤ saved I H B l a b then l else r := rfl
    rw [hc']
    split
    · exact ⟨hl,hdl,le_rfl,by assumption⟩
    · exact ⟨hr,Subset.trans hdr hB,le_of_not_ge (by assumption),le_rfl⟩
  obtain ⟨hok,hd,hl',hr'⟩ := hy
  have heq : ∀ t, removed I H t ⊆ S →
      (saved I H B t a b : ℝ) = ∑ e ∈ removed I H t, c e :=
    fun t hsub => saved_eq I h H B t a b c (fun e h' => hc e (hsub h'))
  have hl'' := (Nat.cast_le (α := ℝ)).mpr hl'
  have hr'' := (Nat.cast_le (α := ℝ)).mpr hr'
  rw [heq l hdl,heq ys hd] at hl''
  rw [heq r (Subset.trans hdr hB),heq ys hd] at hr''
  have hs := two_price_savings S (selection I.2.2 B) (removed I H l) (removed I H r)
    (removed I H ys) c a b (by exact_mod_cast ha) (by exact_mod_cast hab) hB hc hdl hdr hn hm hl'' hr''
  have hsum : (∑ e ∈ S, c e) = ∑ e ∈ Half.halves x, c e := by
    refine sum_subset sdiff_subset fun e he' hn' => hz e ?_
    exact by_contra fun he'' => hn' (mem_sdiff.mpr ⟨he',he''⟩)
  refine ⟨hok.1,hok.2.1,hok.2.2.1,hok.2.2.2.1,?_⟩
  change (∑ e ∈ selection I.2.2 ys, c e) ≤ _
  rw [price_cost I h H Z ys q x c ht hz hok hd,← hsum]
  exact add_le_add le_rfl hs

/-- The common denominator need not be supplied to the algorithm. It
cancels from both the savings comparison and the approximation factor. -/
theorem two_price_scaled (I : Input) (h : Valid I) (O H Z B : List ℕ)
    (q a b : ℕ) (x c : Entry I.2.2 → ℝ) (d : ℝ) (hd : 0 < d)
    (hq : 2 ∣ q) (ha : 0 < a) (hab : a ≤ b) (hx : (network I h).UniformLP q x)
    (hh : Half.HalfIntegral x) (ho : selection I.2.2 O = Half.ones x)
    (ht : selection I.2.2 H = Half.halves x)
    (hz : ∀ e ∈ selection I.2.2 Z, c e = 0)
    (hB : selection I.2.2 B ⊆ Half.halves x \ selection I.2.2 Z)
    (hc : ∀ e ∈ Half.halves x \ selection I.2.2 Z,
      d * c e = if e ∈ selection I.2.2 B then (b : ℝ) else a) :
    let ys := roundTwoPrices (((I,O,H),q),(Z,B),a,b)
    ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
    (network I h).UniformFeasible q (selection I.2.2 ys) ∧
    Half.ones x ∪ selection I.2.2 Z ⊆ selection I.2.2 ys ∧
    (∑ e ∈ selection I.2.2 ys, c e) ≤ (∑ e ∈ Half.ones x, c e) +
      (5 * (b : ℝ) - 3 * a) / (3 * (2 * b - a)) * (∑ e ∈ Half.halves x, c e) := by
  obtain ⟨hn,hk,hf,hu,hb⟩ :=
    two_price_polytime.2 I h O H Z B q a b x (fun e => d * c e) hq ha hab hx hh ho ht
      (fun e he => by rw [hz e he,mul_zero]) hB hc
  rw [← mul_sum,← mul_sum,← mul_sum,mul_left_comm _ d,← mul_add] at hb
  exact ⟨hn,hk,hf,hu,(mul_le_mul_iff_right₀ hd).mp hb⟩

/-- At prices one and two the same program attains the factor 14/9 with
respect to the supplied half-integral vector, for any even demand. -/
theorem one_two_polytime :
    ComputableInPolyTime roundTwoPrices encTwoPriceInput encNames ∧
    ∀ (I : Input) (h : Valid I) (O H Z B : List ℕ) (q : ℕ) (x c : Entry I.2.2 → ℝ),
      2 ∣ q → (network I h).UniformLP q x → Half.HalfIntegral x →
      selection I.2.2 O = Half.ones x → selection I.2.2 H = Half.halves x →
      (∀ e ∈ Half.ones x, 0 ≤ c e) → (∀ e ∈ selection I.2.2 Z, c e = 0) →
      selection I.2.2 B ⊆ Half.halves x \ selection I.2.2 Z →
      (∀ e ∈ Half.halves x \ selection I.2.2 Z,
        c e = if e ∈ selection I.2.2 B then 2 else 1) →
      let ys := roundTwoPrices (((I,O,H),q),(Z,B),1,2)
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).UniformFeasible q (selection I.2.2 ys) ∧
      (∑ e ∈ selection I.2.2 ys, c e) ≤ 14 / 9 * ∑ e, c e * x e := by
  refine ⟨roundTwoPrices_polytime,?_⟩
  intro I h O H Z B q x c hq hx hh ho ht hu hz hB hc
  obtain ⟨hn,hk,hf,_,hb⟩ := two_price_polytime.2 I h O H Z B q 1 2 x c hq (by decide)
    (by decide) hx hh ho ht hz hB (by simpa only [Nat.cast_ofNat,Nat.cast_one] using hc)
  have hw : (∑ e, c e * x e) =
      (∑ e ∈ Half.ones x, c e) + (∑ e ∈ Half.halves x, c e) / 2 := by
    unfold Half.ones Half.halves
    rw [sum_filter,sum_filter,div_eq_mul_inv,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rcases hh e with h|h|h <;> norm_num [h]
  refine ⟨hn,hk,hf,?_⟩
  norm_num only [Nat.cast_ofNat,Nat.cast_one] at hb
  linarith only [hw,hb,sum_nonneg hu]

end MAP.Backend
