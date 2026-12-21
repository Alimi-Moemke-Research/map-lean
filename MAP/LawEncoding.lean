/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LawEncodingCore
public import MAP.WeightedMain
public import MAP.WeightedShort
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum

/-!
# Common denominators for weighted rounding

With h half-links, at most h + 1 indexed outcomes suffice. For the
13/16 marginals the common denominator is at most 16 (h + 1)!.
For the 4/5 marginals it is at most 5 (h + 1)!. We also bound the
binary lengths of both the denominator and every positive numerator.
These are bounds on the representations of the output laws.
-/

@[expose] public section
namespace MAP.Weighted

open Finset MAP.Half

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E} {x p : E → ℝ}
    {d B : ℕ} {α : ℝ}

theorem HasLaw.encode (h : HasLaw G α B) (hd : 0 < d)
    (hp : ∃ b : ℤ, (d : ℝ) * α = b) : EncodedLaw G (fun _ => α) d (Fintype.card E + 1) := by
  obtain ⟨I,s,μ,L,_,h⟩ := h
  exact h.encode hd (fun _ => hp)

theorem EncodedLaw.decode
    (h : EncodedLaw (normalized G x) (fun _ => α) d B) :
    EncodedLaw G (probabilities x α) d B := by
  obtain ⟨m,D,n,P,hm,hD,hf,hs,hn,hl⟩ := h
  exact ⟨m,D,n,_,hm,hD,hf,hs,hn,hl.decode⟩

/-- All half-link marginals are 13/16, with a bounded common denominator. -/
theorem weighted_law_encoded (G : Network V F E) (hs : HalfSafe G) :
    EncodedLaw G (fun _ => 13 / 16) 16 (Fintype.card E + 1) :=
  (weighted_law G hs).encode (by decide) ⟨13,by norm_num⟩

/-- Only the half-links contribute to the denominator bound. -/
theorem weighted_half_law_encoded (G : Network V F E) (x : E → ℝ)
    (hx : G.LPFeasible x) (hh : HalfIntegral x) :
    EncodedLaw G (probabilities x (13 / 16)) 16 ((halves x).card + 1) := by
  have h := (weighted_law_encoded _ (normalized_safe G x hx hh)).decode
  rwa [Fintype.card_coe] at h

theorem ShortLeaves.law_encoded (h : ShortLeaves G) (hs : HalfSafe G) :
    EncodedLaw G (fun _ => 4 / 5) 5 (Fintype.card E + 1) :=
  (h.law hs).encode (by decide) ⟨4,by norm_num⟩

theorem short_half_law_encoded (x : E → ℝ) (hx : G.LPFeasible x) (hh : HalfIntegral x)
    (h : ShortLeaves (normalized G x)) :
    EncodedLaw G (probabilities x (4 / 5)) 5 ((halves x).card + 1) := by
  have h' := (h.law_encoded (normalized_safe G x hx hh)).decode
  rwa [Fintype.card_coe] at h'

private theorem bits_of_factorial_bound {n : ℕ} (hn : 0 < n) (hd : d ≤ 16)
    (hb : n ≤ d * B.factorial) : n.log2 + 1 ≤ 5 + (B.log2 + 1) * B := by
  have hp : B ≤ 2 ^ (B.log2 + 1) := by
    by_cases hz : B = 0
    · simp [hz]
    · exact ((Nat.log2_lt hz).mp (Nat.lt_succ_self _)).le
  have hf := (Nat.factorial_le_pow B).trans (Nat.pow_le_pow_left hp B)
  apply (Nat.log2_lt hn.ne').mpr
  rw [pow_add,pow_mul]
  exact lt_of_le_of_lt (hb.trans (Nat.mul_le_mul_left d hf))
    (Nat.mul_lt_mul_of_pos_right (show d < 2 ^ 5 by omega) (Nat.pow_pos (Nat.pow_pos (by decide))))

/-- For either denominator bound the binary length of each integer in the
probability table is at most five plus B times the binary length of B. -/
theorem EncodedLaw.bit_bound (h : EncodedLaw G p d B) (hd : d ≤ 16) :
    ∃ (m D : ℕ) (n : Fin m → ℕ) (P : Fin m → Finset E),
      m ≤ B ∧ 0 < D ∧ (∑ i, n i) = D ∧
      D.log2 + 1 ≤ 5 + (B.log2 + 1) * B ∧
      (∀ i, 0 < n i ∧ (n i).log2 + 1 ≤ 5 + (B.log2 + 1) * B) ∧
      Law G p univ (fun i => (n i : ℝ) / D) P := by
  obtain ⟨m,D,n,P,hm,hD,hf,hs,hn,hl⟩ := h
  exact ⟨m,D,n,P,hm,hD,hs,bits_of_factorial_bound hD hd hf,
    fun i => ⟨(hn i).1,bits_of_factorial_bound (hn i).1 hd ((hn i).2.trans hf)⟩,hl⟩

end MAP.Weighted
