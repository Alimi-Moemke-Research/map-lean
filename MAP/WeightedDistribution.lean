/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedHalf
import MAP.CompressLaw

/-!
# Compressing and decoding the final distribution

Compression costs one extra support point beyond the number of half-links.
Adding back the prescribed unit labels and recording the zero coordinates
does not change the support size.
-/

@[expose] public section
namespace MAP.Weighted

open Finset MAP.Half

variable {V F E I : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E} {x : E → ℝ}
    {α : ℝ} {B : ℕ}

theorem HasLaw.compress (h : HasLaw G α B) : HasLaw G α (Fintype.card E + 1) := by
  obtain ⟨I,s,μ,L,_,h⟩ := h
  obtain ⟨t,ν,hsub,hcard,hpos,htot,hm⟩ := compress_law s μ L h.pos h.total
  exact ⟨I,t,ν,L,hcard,hpos,htot,fun i hi => h.feasible i (hsub hi),
    fun e => (hm e).trans (h.marginal e)⟩

noncomputable def probabilities (x : E → ℝ) (α : ℝ) (e : E) : ℝ :=
  if x e = 1 then 1 else if x e = 1 / 2 then α else 0

/-- In every outcome each unit label is purchased, and every zero label
is absent. The inclusion probabilities on the other labels do not change. -/
theorem Law.decode {s : Finset I} {μ : I → ℝ} {L : I → Finset ↥(halves x)}
    (h : Law (normalized G x) (fun _ => α) s μ L) :
    Law G (probabilities x α) s μ (fun i => decoded x (L i)) := by
  refine ⟨h.pos,h.total,fun i hi => decoded_feasible G x (h.feasible i hi),?_⟩
  intro e
  by_cases hu : x e = 1
  · simp [decoded,probabilities,hu,h.total]
  by_cases hh : x e = 1 / 2
  · let z : ↥(halves x) := ⟨e,(mem_halves x).mpr hh⟩
    have hm (i : I) : e ∈ (L i).map (incl (halves x)) ↔ z ∈ L i :=
      mem_map' (incl (halves x)) (a := z) (s := L i)
    rw [probabilities,ite_eq_right hu,ite_eq_left hh]
    simpa only [decoded,mem_union,mem_ones,hu,false_or,hm]
      using h.marginal z
  · have hm (i : I) : e ∉ (L i).map (incl (halves x)) := by
      intro he
      obtain ⟨z,_,rfl⟩ := mem_map.mp he
      exact hh ((mem_halves x).mp z.property)
    rw [probabilities,ite_eq_right hu,ite_eq_right hh]
    simp [decoded,hu,hm]

theorem HasLaw.decode (h : HasLaw (normalized G x) α B) :
    ∃ (I : Type) (s : Finset I) (μ : I → ℝ) (L : I → Finset E),
      s.card ≤ (halves x).card + 1 ∧ Law G (probabilities x α) s μ L := by
  obtain ⟨I,s,μ,L,hcard,hl⟩ := h.compress
  rw [Fintype.card_coe] at hcard
  exact ⟨I,s,μ,_,hcard,hl.decode⟩

end MAP.Weighted
