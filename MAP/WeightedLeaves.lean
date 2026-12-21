/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Augmenting a connected distribution by a uniform color

Every bridge cut gains a new crossing label. Choosing a uniformly
distributed color adds each previously absent link with probability
five eighths and multiplies the support size by eight.
-/

@[expose] public section
namespace MAP.Weighted
open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E I : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E} {T : Finset E}

def augment (T : Finset E) (C : E → Coloring.Palette) (k : Fin 8) : Finset E :=
  T ∪ univ.filter (fun e => k ∈ C e)

@[simp] theorem mem_augment {C : E → Coloring.Palette} {e : E} {k : Fin 8} :
    e ∈ augment T C k ↔ e ∈ T ∨ k ∈ C e := by simp [augment]

theorem augment_feasible (hc : Connected G T) {C : E → Coloring.Palette}
    (h : ∀ U, Thin G T U → ∀ k : Fin 8, ∃ e ∈ covers G T U, k ∈ C e) (k : Fin 8) :
    G.Feasible (augment T C k) := by
  intro U hu
  have hsub : edgeCut G.paid U ∩ T ⊆ edgeCut G.paid U ∩ augment T C k :=
    fun e he => mem_inter.mpr ⟨(mem_inter.mp he).1,mem_augment.mpr (.inl (mem_inter.mp he).2)⟩
  have hb := hc U hu
  by_cases ht : cutCount G T U = 1
  · obtain ⟨e,he,hk⟩ := h U ⟨hu,ht⟩ k
    obtain ⟨he',hn⟩ := mem_sdiff.mp he
    have hs := card_lt_card ((ssubset_iff_of_subset hsub).mpr
      ⟨e,mem_inter.mpr ⟨he',mem_augment.mpr (.inr hk)⟩,fun h => hn (mem_inter.mp h).2⟩)
    unfold cutCount at ht
    omega
  · have := card_le_card hsub
    unfold cutCount at hb ht
    omega

omit [Fintype V] [Fintype F] [DecidableEq V] in
private theorem color_mass {C : E → Coloring.Palette} {e : E}
    (hc : (C e).card = 5) (m : ℝ) :
    (∑ k : Fin 8, if e ∈ augment T C k then m / 8 else 0) =
      5 / 8 * m + 3 / 8 * (if e ∈ T then m else 0) := by
  by_cases h : e ∈ T
  · simp [h]
    ring
  · simp only [mem_augment,h,false_or,ite_false,← sum_filter,filter_mem_eq_inter,
      univ_inter,sum_const,hc,nsmul_eq_mul]
    ring

/-- Each connected outcome satisfies the matching condition on special
vertices. -/
structure ConnectedLaw (G : Network V F E) (s : Finset I)
    (μ : I → ℝ) (T : I → Finset E) : Prop where
  pos : ∀ i ∈ s, 0 < μ i
  total : ∑ i ∈ s, μ i = 1
  marginal : ∀ e, (∑ i ∈ s, if e ∈ T i then μ i else 0) = 1 / 2
  connected : ∀ i ∈ s, Connected G (T i)
  matching : ∀ i ∈ s, Matching G (T i)

theorem ConnectedLaw.augment_law (hs : HalfSafe G) (hl : Leaf G)
    {s : Finset I} {μ : I → ℝ} {T : I → Finset E} (h : ConnectedLaw G s μ T) :
    HasLaw G (13 / 16) (s.card * 8) := by
  classical
  have hcolor (i : I) : ∃ C : E → Coloring.Palette,
      i ∈ s → (∀ e, (C e).card = 5) ∧ ∀ k, G.Feasible (augment (T i) C k) := by
    by_cases hi : i ∈ s
    · obtain ⟨C,hcard,hcover⟩ :=
        color_bridges hs hl (h.connected i hi) (h.matching i hi)
      exact ⟨C,fun _ => ⟨hcard,augment_feasible (h.connected i hi) hcover⟩⟩
    exact ⟨fun _ => ∅,fun h' => (hi h').elim⟩
  choose C hC using hcolor
  refine ⟨I × Fin 8,s ×ˢ univ,fun z => μ z.1 / 8,fun z => augment (T z.1) (C z.1) z.2,
    by simp,?_,?_,?_,?_⟩
  · intro z hz
    exact div_pos (h.pos _ (mem_product.mp hz).1) (by norm_num)
  · rw [sum_product]
    trans ∑ i ∈ s, μ i
    · apply sum_congr rfl
      intro i _
      simp
      ring
    exact h.total
  · intro z hz
    exact (hC z.1 (mem_product.mp hz).1).2 z.2
  · intro e
    rw [sum_product]
    trans ∑ i ∈ s, (5 / 8 * μ i + 3 / 8 * (if e ∈ T i then μ i else 0))
    · exact sum_congr rfl (fun i hi => color_mass ((hC i hi).1 e) _)
    · rw [sum_add_distrib,← mul_sum,← mul_sum,h.total,h.marginal]
      norm_num

end MAP.Weighted
