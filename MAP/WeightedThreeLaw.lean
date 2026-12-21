/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedThree
public import MAP.WeightedSeparated
public import MAP.WeightedLeaves
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Four-fifths marginals from separated special vertices

Use the same order of bridge cuts as for the eight-color construction.
The separation hypothesis prevents a link from completing two special
rows simultaneously.
-/

@[expose] public section
namespace MAP.Weighted.Three
open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E I : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E} {T : Finset E}

private theorem apart_system (hs : HalfSafe G) (hl : Leaf G) (hc : Connected G T)
    (hm : Separated G T) {r : V} (hr : ¬ MAP.Weighted.Special G T r) :
    Apart (Order.system hs hl hc hm.1 hr) := by
  intro U W hu hw hne
  obtain ⟨a,ha,ha'⟩ := U.property.1.singleton hs hl hr U.property.2 hu
  obtain ⟨b,hb,hb'⟩ := W.property.1.singleton hs hl hr W.property.2 hw
  change Disjoint (covers G T U.val) (covers G T W.val)
  rw [ha,hb]
  exact hm.2 a b ha' hb' (fun h => hne (Subtype.ext (by rw [ha,hb,h])))

theorem color_bridges (hs : HalfSafe G) (hl : Leaf G) (hc : Connected G T)
    (hm : Separated G T) :
    ∃ C : E → Colors, (∀ e, (C e).card = 3) ∧
      ∀ U, Thin G T U → ∀ k : Fin 5, ∃ e ∈ covers G T U, k ∈ C e := by
  by_cases hn : Nonempty V
  · obtain ⟨r,hr⟩ := hm.1.root hn
    obtain ⟨C,hcard,h⟩ := color _ (apart_system hs hl hc hm hr)
    refine ⟨C,hcard,?_⟩
    intro U hu k
    by_cases hmem : r ∈ U
    · have h' : ∃ e ∈ covers G T Uᶜ, k ∈ C e :=
        h ⟨Uᶜ,hu.compl,notMem_compl.mpr hmem⟩ k
      rwa [covers_compl] at h'
    exact h ⟨U,hu,hmem⟩ k
  · obtain ⟨P,_,hp⟩ := exists_subset_card_eq
      (s := (univ : Colors)) (n := 3) (by decide)
    exact ⟨fun _ => P,fun _ => hp,fun _ h => (hn ⟨h.1.1.choose⟩).elim⟩

def augment (T : Finset E) (C : E → Colors) (k : Fin 5) : Finset E :=
  T ∪ univ.filter (fun e => k ∈ C e)

@[simp] theorem mem_augment {C : E → Colors} {e : E} {k : Fin 5} :
    e ∈ augment T C k ↔ e ∈ T ∨ k ∈ C e := by simp [augment]

theorem augment_feasible (hc : Connected G T) {C : E → Colors}
    (h : ∀ U, Thin G T U → ∀ k : Fin 5, ∃ e ∈ covers G T U, k ∈ C e) (k : Fin 5) :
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
private theorem color_mass {C : E → Colors} {e : E}
    (hc : (C e).card = 3) (m : ℝ) :
    (∑ k : Fin 5, if e ∈ augment T C k then m / 5 else 0) =
      3 / 5 * m + 2 / 5 * (if e ∈ T then m else 0) := by
  by_cases h : e ∈ T
  · simp [h]
    ring
  · simp only [mem_augment,h,false_or,ite_false,← sum_filter,filter_mem_eq_inter,
      univ_inter,sum_const,hc,nsmul_eq_mul]
    ring

theorem augment_law (hs : HalfSafe G) (hl : Leaf G)
    {s : Finset I} {μ : I → ℝ} {T : I → Finset E} (h : ConnectedLaw G s μ T)
    (hm : ∀ i ∈ s, Separated G (T i)) :
    HasLaw G (4 / 5) (s.card * 5) := by
  classical
  have hcolor (i : I) : ∃ C : E → Colors,
      i ∈ s → (∀ e, (C e).card = 3) ∧ ∀ k, G.Feasible (augment (T i) C k) := by
    by_cases hi : i ∈ s
    · obtain ⟨C,hcard,hcover⟩ :=
        color_bridges hs hl (h.connected i hi) (hm i hi)
      exact ⟨C,fun _ => ⟨hcard,augment_feasible (h.connected i hi) hcover⟩⟩
    exact ⟨fun _ => ∅,fun h' => (hi h').elim⟩
  choose C hC using hcolor
  refine ⟨I × Fin 5,s ×ˢ univ,fun z => μ z.1 / 5,fun z => augment (T z.1) (C z.1) z.2,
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
    trans ∑ i ∈ s, (3 / 5 * μ i + 2 / 5 * (if e ∈ T i then μ i else 0))
    · exact sum_congr rfl (fun i hi => color_mass ((hC i hi).1 e) _)
    · rw [sum_add_distrib,← mul_sum,← mul_sum,h.total,h.marginal]
      norm_num

end MAP.Weighted.Three
