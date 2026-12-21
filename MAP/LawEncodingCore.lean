/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LawEncodingBasis
public import MAP.LawDenominator
public import MAP.WeightedGlue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integer encoding of distributions with rational marginals

The 0/1 system records one row for total probability and one for each
label. If d clears the marginals, all probabilities in the compressed
law have a common denominator at most d times the factorial of the number
of retained outcomes. The outcomes have indices in a finite interval.
-/

@[expose] public section
namespace MAP.Weighted

open Finset MAP.BasicPoint

/-- Compress a nonnegative vector while preserving binary measurements.
The selected coordinates form an injective list of the original labels. -/
theorem encode_binary {I R : Type} [Fintype I] [Fintype R]
    (M : R → I → ℝ) (hm : ∀ r i, M r i = 0 ∨ M r i = 1)
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) {d : ℕ} (hd : 0 < d)
    (hb : ∀ r, ∃ b : ℤ, (d : ℝ) * (∑ i, M r i * x i) = b) :
    ∃ (m D : ℕ) (f : Fin m ↪ I) (n : Fin m → ℕ), m ≤ Fintype.card R ∧
      0 < D ∧ D ≤ d * m.factorial ∧ (∀ i, 0 < n i) ∧
      ∀ r, (∑ i, M r (f i) * ((n i : ℝ) / D)) = ∑ i, M r i * x i := by
  classical
  obtain ⟨y,hy,hcard,hs,hr⟩ := spanning_equations M x hx
  obtain ⟨A,hdet,hA,hb'⟩ := square_binary M hm y hy hs d (fun r => by rw [hr]; exact hb r)
  obtain ⟨k,hk,hfac,hnum⟩ := law_denominator A hdet hA
    (fun j => (d : ℝ) * y j.val) (fun j => mul_nonneg (Nat.cast_nonneg _) (hy _)) hb'
  choose w hw using hnum
  let m := Fintype.card ↥(support y)
  let e : Fin m ≃ ↥(support y) := (Fintype.equivFin _).symm
  let f : Fin m ↪ I := ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective⟩
  let D := d * k
  let n := fun i => w (e i)
  have hD : 0 < D := Nat.mul_pos hd hk
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hn (i : Fin m) : (n i : ℝ) = y (f i) * (D : ℝ) := by
    rw [show (n i : ℝ) = _ from (hw (e i)).symm]
    simp only [D,Nat.cast_mul]
    change (k : ℝ) * (d * y (f i)) = y (f i) * (d * k)
    ac_rfl
  refine ⟨m,D,f,n,by simpa only [m,Fintype.card_coe] using hcard,hD,
    Nat.mul_le_mul_left _ hfac,?_,?_⟩
  · intro i
    apply (Nat.cast_pos (α := ℝ)).mp
    rw [hn]
    exact mul_pos (mem_support.mp (e i).property) hD'
  · intro r
    simp_rw [div_eq_iff hD'.ne' |>.mpr (hn _)]
    rw [← hr]
    calc
      _ = ∑ j : ↥(support y), M r j.val * y j.val :=
        e.sum_comp (fun j => M r j.val * y j.val)
      _ = ∑ j ∈ support y, M r j * y j := sum_coe_sort _ (fun j => M r j * y j)
      _ = _ := by
        apply sum_subset (subset_univ _)
        intro j _ hj
        have hz := le_antisymm (le_of_not_gt (fun h => hj (mem_support.mpr h))) (hy j)
        simp [hz]

variable {V F E I : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E} {p : E → ℝ}
    {s : Finset I} {μ : I → ℝ} {L : I → Finset E}

/-- An explicit finite distribution on at most B outcomes. All numerators
are positive, sum to the denominator, and have the same size bound. -/
def EncodedLaw (G : Network V F E) (p : E → ℝ) (d B : ℕ) : Prop :=
  ∃ (m D : ℕ) (n : Fin m → ℕ) (P : Fin m → Finset E),
    m ≤ B ∧ 0 < D ∧ D ≤ d * B.factorial ∧ (∑ i, n i) = D ∧
      (∀ i, 0 < n i ∧ n i ≤ D) ∧ Law G p univ (fun i => (n i : ℝ) / D) P

theorem Law.encode (h : Law G p s μ L) {d : ℕ} (hd : 0 < d)
    (hp : ∀ e, ∃ b : ℤ, (d : ℝ) * p e = b) :
    EncodedLaw G p d (Fintype.card E + 1) := by
  classical
  let M : Option E → ↥s → ℝ := fun r i =>
    match r with
    | none => 1
    | some e => if e ∈ L i.val then 1 else 0
  let x := fun i : ↥s => μ i.val
  have hm (r : Option E) (i : ↥s) : M r i = 0 ∨ M r i = 1 := by
    cases r with
    | none => exact .inr rfl
    | some e => by_cases he : e ∈ L i.val <;> simp [M,he]
  have ht : (∑ i, M none i * x i) = 1 := by
    simpa only [M,x,one_mul,sum_coe_sort] using h.total
  have he (e : E) : (∑ i, M (some e) i * x i) = p e := by
    rw [← h.marginal,← sum_coe_sort s (fun i => if e ∈ L i then μ i else 0)]
    simp only [M,x,ite_mul,one_mul,zero_mul]
  have hb (r : Option E) : ∃ b : ℤ, (d : ℝ) * (∑ i, M r i * x i) = b := by
    cases r with
    | none => exact ⟨d,by rw [ht,mul_one,Int.cast_natCast]⟩
    | some e => rw [he]; exact hp e
  obtain ⟨m,D,f,n,hcard,hD,hh,hn,hrow⟩ :=
    encode_binary M hm x (fun i => (h.pos _ i.property).le) hd hb
  rw [Fintype.card_option] at hcard
  have ht' : (∑ i, (n i : ℝ) / D) = 1 := by
    simpa only [M,one_mul] using (hrow none).trans ht
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hsum : (∑ i, n i) = D := by
    have hh' : (∑ i, (n i : ℝ)) = D := by
      simp only [div_eq_mul_inv,← sum_mul] at ht'
      exact (div_eq_one_iff_eq hD'.ne').mp (by rwa [div_eq_mul_inv])
    exact_mod_cast hh'
  refine ⟨m,D,n,fun i => L (f i).val,hcard,hD,hh.trans (Nat.mul_le_mul_left _
    (Nat.factorial_le hcard)),hsum,?_,?_,ht',?_,?_⟩
  · intro i
    exact ⟨hn i,hsum ▸ single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i)⟩
  · exact fun i _ => div_pos (Nat.cast_pos.mpr (hn i)) hD'
  · exact fun i _ => h.feasible _ (f i).property
  · intro e
    simpa only [M,ite_mul,one_mul,zero_mul] using (hrow (some e)).trans (he e)

end MAP.Weighted
