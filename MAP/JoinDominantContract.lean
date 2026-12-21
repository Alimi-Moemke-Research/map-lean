/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.JoinDominantLocal
public import MAP.WeightedContraction
import MAP.Contraction

/-!
# Contracting one side of a tight odd cut

The complementary shore is represented by a new terminal. Every odd
cut may be oriented away from this terminal, and then lifts to an odd
cut of the original graph. All labels survive, including loops.
-/

@[expose] public section
namespace MAP.Join

open Finset Cslib.Multigraph MAP.Contraction
open MAP.Weighted (keep keep_inj)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : E → Sym2 V) (T S : Finset V) (x : E → ℝ)

/-- The retained terminals and the vertex representing the other odd shore. -/
def terminals : Finset (Option S) := insert none ((S ∩ T).image (keep S))

omit [Fintype V] in
theorem keep_none {U : Finset V} (hu : U ⊆ S) : none ∉ U.image (keep S) := by
  intro hn
  obtain ⟨v,hv,he⟩ := mem_image.mp hn
  simp [keep,hu hv] at he

omit [Fintype V] in
theorem keep_card {U : Finset V} (hu : U ⊆ S) : (U.image (keep S)).card = U.card :=
  card_image_of_injOn fun _ hv _ _ he => keep_inj (hu hv) he

omit [Fintype V] in
theorem terminals_even (ho : (S ∩ T).card % 2 = 1) : (terminals T S).card % 2 = 0 := by
  rw [terminals,card_insert_of_notMem (keep_none S inter_subset_left),
    keep_card S inter_subset_left]
  omega

theorem terminals_count (U : Finset (Option S)) (hn : none ∉ U) :
    (lift (keep S) U ∩ T).card = (U ∩ terminals T S).card := by
  have hsub : lift (keep S) U ⊆ S := by
    intro v hv
    by_contra hv'
    have h := (mem_lift _).mp hv
    simp [keep,hv',hn] at h
  have he : (lift (keep S) U ∩ T).image (keep S) = U ∩ terminals T S := by
    ext z
    constructor
    · intro hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      obtain ⟨hu,ht⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨(mem_lift _).mp hu,mem_insert.mpr (.inr
        (mem_image_of_mem _ (mem_inter.mpr ⟨hsub hu,ht⟩)))⟩
    · intro hz
      obtain ⟨hu,hz⟩ := mem_inter.mp hz
      rcases mem_insert.mp hz with rfl|hz
      · exact (hn hu).elim
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact mem_image_of_mem _ (mem_inter.mpr ⟨(mem_lift _).mpr hu,(mem_inter.mp hv).2⟩)
  rw [← he,keep_card S (inter_subset_left.trans hsub)]

omit [DecidableEq E] in
theorem child_safe (ho : (S ∩ T).card % 2 = 1) (hs : Safe G T x) :
    Safe (Sym2.map (keep S) ∘ G) (terminals T S) x := by
  have h (U : Finset (Option S)) (hn : none ∉ U)
      (hu : (U ∩ terminals T S).card % 2 = 1) :
      1 ≤ ∑ e ∈ edgeCut (Sym2.map (keep S) ∘ G) U, x e := by
    have hc : edgeCut G (lift (keep S) U) = edgeCut (Sym2.map (keep S) ∘ G) U :=
      Finset.ext fun _ => mem_cut_lift G (keep S) U
    rw [← hc]
    exact hs _ (by rwa [terminals_count T S U hn])
  intro U hu
  by_cases hn : none ∈ U
  · have hh := h Uᶜ (by simp [hn]) (odd_compl _ (terminals_even T S ho) hu)
    rwa [edgeCut_compl] at hh
  exact h U hn hu

theorem child_local {P : Finset E}
    (h : Hit (Sym2.map (keep S) ∘ G) (terminals T S) P) : LocalHit G T S P := by
  intro U hu ho
  have hl : lift (keep S) (U.image (keep S)) = U := by
    ext v
    rw [mem_lift,mem_image]
    constructor
    · rintro ⟨w,hw,he⟩
      exact keep_inj (hu hw) he ▸ hw
    · exact fun hv => ⟨v,hv,rfl⟩
  have hn := keep_none S hu
  have hh : ((U.image (keep S)) ∩ terminals T S).card % 2 = 1 := by
    rw [← terminals_count T S _ hn,hl,ho]
  have hc : edgeCut G (lift (keep S) (U.image (keep S))) =
      edgeCut (Sym2.map (keep S) ∘ G) (U.image (keep S)) :=
    Finset.ext fun _ => mem_cut_lift G (keep S) _
  rw [hl] at hc
  rw [hc]
  exact h _ hh

theorem child_law (h : HasLaw (Sym2.map (keep S) ∘ G) (terminals T S) x) :
    HasLocalLaw G T x S := by
  obtain ⟨I,s,μ,L,hl⟩ := h
  exact ⟨I,s,μ,L,hl.pos,hl.total,fun i hi => child_local G T S (hl.feasible i hi),hl.marginal⟩

omit [DecidableEq E] in
theorem child_smaller (h : 2 ≤ Sᶜ.card) : Fintype.card (Option S) < Fintype.card V := by
  rw [Fintype.card_option,Fintype.card_coe]
  have := card_add_card_compl S
  omega

end MAP.Join
