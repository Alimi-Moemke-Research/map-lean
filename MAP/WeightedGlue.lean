/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedSplit
public import MAP.WeightedCoupling
import MAP.BoundedPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Distributions glued along a three-edge cut

Each child specifies its marginals only on the edges visible in that
contraction. The two boundary marginals determine the entire joint law
because a feasible outcome selects at least one of the boundary links.
This gives a sparse coupling even when the prescribed marginals vary by
edge. The last theorem specializes to 13/16 on every half-link.
-/

@[expose] public section
namespace MAP.Weighted
open Finset Cslib.Multigraph Cslib.WeightedCut MAP.EvenCuts

variable {V F E I J : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E]

structure LocalLaw (G : Network V F E) (S : Finset V) (p : E → ℝ)
    (s : Finset I) (μ : I → ℝ) (L : I → Finset E) : Prop where
  pos : ∀ i ∈ s, 0 < μ i
  total : ∑ i ∈ s, μ i = 1
  feasible : ∀ i ∈ s, Local G S (L i)
  marginal : ∀ e, Visible G S e → (∑ i ∈ s, if e ∈ L i then μ i else 0) = p e

structure Law (G : Network V F E) (p : E → ℝ)
    (s : Finset I) (μ : I → ℝ) (L : I → Finset E) : Prop where
  pos : ∀ i ∈ s, 0 < μ i
  total : ∑ i ∈ s, μ i = 1
  feasible : ∀ i ∈ s, G.Feasible (L i)
  marginal : ∀ e, (∑ i ∈ s, if e ∈ L i then μ i else 0) = p e

variable {G : Network V F E} {S : Finset V} {p : E → ℝ}
    {s : Finset I} {μ : I → ℝ} {L : I → Finset E}
    {t : Finset J} {ν : J → ℝ} {R : J → Finset E} {a b : E}

private theorem selected {P : Finset E} (h : Local G S P) (hs : S.Nonempty)
    (hf : (edgeCut G.free S).card = 1) (he : edgeCut G.paid S = {a,b}) :
    a ∈ P ∨ b ∈ P := by
  by_contra hn
  have hempty : edgeCut G.paid S ∩ P = ∅ := by
    rw [he]
    ext e
    simp only [mem_inter,mem_insert,mem_singleton,notMem_empty,iff_false]
    grind
  have hc := h S Subset.rfl hs
  rw [cutCount,hf,hempty,card_empty] at hc
  omega

private def pattern (a b : E) (P : Finset E) : ℕ :=
  if a ∈ P then if b ∈ P then 2 else 1 else 0

omit [Fintype E] in
private theorem pattern_agrees {P Q : Finset E}
    (hp : a ∈ P ∨ b ∈ P) (hq : a ∈ Q ∨ b ∈ Q)
    (he : pattern a b P = pattern a b Q) :
    (a ∈ P ↔ a ∈ Q) ∧ (b ∈ P ↔ b ∈ Q) := by
  unfold pattern at he
  grind

/-- On the three possible boundary patterns, every function is affine
in the two inclusion indicators. -/
private theorem pattern_sum (hl : LocalLaw G S p s μ L)
    (hs : S.Nonempty) (hf : (edgeCut G.free S).card = 1)
    (he : edgeCut G.paid S = {a,b}) (f : ℕ → ℝ) :
    (∑ i ∈ s, μ i * f (pattern a b (L i))) =
      1 * (f 0 + f 1 - f 2) + p a * (f 2 - f 0) + p b * (f 2 - f 1) := by
  have ha : a ∈ edgeCut G.paid S := by simp [he]
  have hb : b ∈ edgeCut G.paid S := by simp [he]
  rw [← hl.total,← hl.marginal a (visible_cut ha Subset.rfl),
    ← hl.marginal b (visible_cut hb Subset.rfl),sum_mul,sum_mul,sum_mul,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hab := selected (hl.feasible i hi) hs hf he
  by_cases ha' : a ∈ L i
  · by_cases hb' : b ∈ L i <;> simp [pattern,ha',hb'] <;> ring
  · simp [pattern,ha',hab.resolve_left ha']
    ring

noncomputable def glued (G : Network V F E) (S : Finset V)
    (L : I → Finset E) (R : J → Finset E) (z : I × J) : Finset E :=
  merge G S (L z.1) (R z.2)

/-- The child distributions can be glued without increasing any marginal
or introducing more outcomes than the total size of their supports. -/
theorem glue_law (hs : IsNonTrivialCut S)
    (hf : (edgeCut G.free S).card = 1) (he : edgeCut G.paid S = {a,b})
    (hl : LocalLaw G S p s μ L) (hr : LocalLaw G Sᶜ p t ν R) :
    ∃ (u : Finset (I × J)) (m : I × J → ℝ),
      u.card ≤ s.card + t.card ∧ Law G p u m (glued G S L R) := by
  have hs' := (nontrivial_compl hs).1
  have hf' : (edgeCut G.free Sᶜ).card = 1 := by rwa [edgeCut_compl]
  have he' : edgeCut G.paid Sᶜ = {a,b} := by rwa [edgeCut_compl]
  have hb : Balanced s μ (fun i => pattern a b (L i)) t ν (fun j => pattern a b (R j)) := by
    intro f
    exact (pattern_sum hl hs.1 hf he f).trans (pattern_sum hr hs' hf' he' f).symm
  obtain ⟨u,m,hcard,hu,hμ,hν⟩ := sparse_coupling hb hl.pos hr.pos
  refine ⟨u,m,hcard,fun z hz => (hu z hz).2.2.1,?_,?_,?_⟩
  · simpa [hl.total] using hμ (fun _ => 1)
  · intro z hz
    obtain ⟨hi,hj,_,hag⟩ := hu z hz
    have hL := hl.feasible z.1 hi
    have hR := hr.feasible z.2 hj
    have hab := pattern_agrees (selected hL hs.1 hf he) (selected hR hs' hf' he') hag
    apply split_glue hL hR
    · rw [hf,he]
      have h := card_insert_le a ({b} : Finset E)
      rw [card_singleton] at h
      omega
    · intro e h
      rw [he,mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact hab.1
      · exact hab.2
  · intro e
    by_cases h : Visible G S e
    · have hsum := hμ (fun i => if e ∈ L i then 1 else 0)
      simp only [mul_ite,mul_one,mul_zero] at hsum
      simpa only [glued,merge_left h] using hsum.trans (hl.marginal e h)
    · have hsum := hν (fun j => if e ∈ R j then 1 else 0)
      simp only [mul_ite,mul_one,mul_zero] at hsum
      simpa only [glued,merge_right h] using hsum.trans (hr.marginal e (visible_compl h))

/-- The selected half-links cost at most 13/16 of their full cost in
some outcome. Adding the fixed cost U gives the desired ratio. -/
theorem Law.cost_bound (h : Law G (fun _ => 13 / 16) s μ L)
    (c : E → ℝ) {U : ℝ} (hU : 0 ≤ U) :
    ∃ i ∈ s, G.Feasible (L i) ∧
      U + (∑ e ∈ L i, c e) ≤ 13 / 8 * (U + (∑ e, c e) / 2) := by
  obtain ⟨i,hi,hbound⟩ :=
    BoundedPrices.marginal_bound univ c s μ L (α := 13 / 16) h.pos h.total
      (fun _ _ => subset_univ _) (fun e _ => h.marginal e)
  exact ⟨i,hi,h.feasible i hi,by linarith⟩

/-- Weighted rounding at a split, given the laws of both contractions. -/
theorem glue_round (hs : IsNonTrivialCut S)
    (hf : (edgeCut G.free S).card = 1) (he : edgeCut G.paid S = {a,b})
    (hl : LocalLaw G S (fun _ => 13 / 16) s μ L)
    (hr : LocalLaw G Sᶜ (fun _ => 13 / 16) t ν R)
    (c : E → ℝ) {U : ℝ} (hU : 0 ≤ U) :
    ∃ P : Finset E, G.Feasible P ∧
      U + (∑ e ∈ P, c e) ≤ 13 / 8 * (U + (∑ e, c e) / 2) := by
  obtain ⟨u,m,_,h⟩ := glue_law hs hf he hl hr
  obtain ⟨i,_,hf',hc⟩ := h.cost_bound c hU
  exact ⟨_,hf',hc⟩

end MAP.Weighted
