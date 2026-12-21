/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestLiftCut
public import MAP.ForestPaths

/-!
# Free edges after suppressing path interiors

A nonsingleton component has exactly two terminals. It therefore
determines a unique compressed free label. Every split pair of
terminals forces a crossing free label in its original component.
-/

@[expose] public section
namespace MAP.Forest.Compression

open Finset Cslib.Multigraph MAP.Contraction

variable {V F E W F' E' : Type} [Fintype V] [Fintype F] [DecidableEq V]
    {G : Network V F E} {H : Network W F' E'} {π : W ↪ V} {ι : E' ↪ E}
    (h : Compression G H π ι) (hf : PathForest G)

include h hf

private theorem ends_of_free {r : F'} {a b : W} (he : H.free r = s(a,b)) :
    ∃ K ∈ parts G, ends G K = {π a,π b} := by
  have hn : a ≠ b := by simpa [he,Sym2.mk_isDiag_iff] using H.free_loopless r
  obtain ⟨K,hK,ha,hb⟩ := (h.pairs a b hn).mp ⟨r,he⟩
  refine ⟨K,hK,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · exact insert_subset (mem_ends.mpr ⟨ha,h.terminal _⟩)
      (singleton_subset_iff.mpr (mem_ends.mpr ⟨hb,h.terminal _⟩))
  · rw [card_pair (π.injective.ne hn),hf.ends_card hK]
    split <;> decide

variable [Fintype F'] [DecidableEq W]

theorem freeMatching : H.FreeMatching := by
  intro a
  refine card_le_one.mpr ?_
  intro r hr s hs
  obtain ⟨b,hb⟩ := Sym2.mem_iff_exists.mp (mem_incidence.mp hr).1
  obtain ⟨c,hc⟩ := Sym2.mem_iff_exists.mp (mem_incidence.mp hs).1
  obtain ⟨K,hK,hbK⟩ := h.ends_of_free hf hb
  obtain ⟨L,hL,hcL⟩ := h.ends_of_free hf hc
  have haK : π a ∈ ends G K := by rw [hbK]; exact mem_insert_self ..
  have haL : π a ∈ ends G L := by rw [hcL]; exact mem_insert_self ..
  have he := part_unique hK hL (mem_ends.mp haK).1 (mem_ends.mp haL).1
  subst L
  have hac : a ≠ c := by simpa [hc,Sym2.mk_isDiag_iff] using H.free_loopless s
  have hcm : π c ∈ ends G K := by rw [hcL]; simp
  rw [hbK,mem_insert,mem_singleton] at hcm
  have hcb := π.injective (hcm.resolve_left (π.injective.ne hac.symm))
  exact h.free_inj (by rw [hc,hb,hcb])

variable [Fintype W]

private theorem split_witness {S : Finset V} {r : F'}
    (hr : r ∈ edgeCut H.free (lift π S)) :
    ∃ f : ↥(edgeCut G.free S), ∃ K ∈ parts G, f.val ∈ edges G K ∧
      ∃ a b, H.free r = s(a,b) ∧ π a ∈ S ∧ π b ∉ S ∧ ends G K = {π a,π b} := by
  obtain ⟨a,ha,b,hb,he⟩ := mem_edgeCut.mp hr
  have haS := (mem_lift π).mp ha
  have hbS := mt (mem_lift π).mpr (mem_compl.mp hb)
  obtain ⟨K,hK,hends⟩ := h.ends_of_free hf he
  have haK : π a ∈ ends G K := by rw [hends]; simp
  have hbK : π b ∈ ends G K := by rw [hends]; simp
  obtain ⟨f,hfS,hfK⟩ := split_exits hK S (mem_ends.mp haK).1 (mem_ends.mp hbK).1 haS hbS
  exact ⟨⟨f,hfS⟩,K,hK,hfK,a,b,he,haS,hbS,hends⟩

theorem free_lift_le (S : Finset V) :
    (edgeCut H.free (lift π S)).card ≤ (edgeCut G.free S).card := by
  choose f hf' using fun r : ↥(edgeCut H.free (lift π S)) => h.split_witness hf r.property
  refine card_le_card_of_injective (f := f) ?_
  intro r s he
  obtain ⟨K,hK,hr,a,b,har,_,hb,hend⟩ := hf' r
  obtain ⟨L,hL,hs,c,d,hcs,hc,_,hend'⟩ := hf' s
  rw [he] at hr
  obtain ⟨u,_,v,_,huv⟩ := mem_edgeCut.mp (f s).property
  have hu : u ∈ G.free (f s).val := by rw [huv]; simp
  have hKL := part_unique hK hL (mem_edges.mp hr u hu) (mem_edges.mp hs u hu)
  subst L
  have hcm : π c ∈ ends G K := by rw [hend']; simp
  rw [hend,mem_insert,mem_singleton] at hcm
  have hca := π.injective (hcm.resolve_right (fun he => hb (he ▸ hc)))
  subst c
  apply Subtype.ext
  exact H.free_unique (h.freeMatching hf)
    (by rw [har]; exact Sym2.mem_mk_left _ _) (by rw [hcs]; exact Sym2.mem_mk_left _ _)

end MAP.Forest.Compression
