/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedPalette

/-!
# Coloring all links of a system

At each step choose five colors, maintaining the bounds on the number
missing and the overlap condition. Strong induction permits arbitrary
tie breaking among links of equal rank.
-/

@[expose] public section
namespace MAP.Weighted.Coloring
open Finset

variable {A E : Type} [DecidableEq E] {H : System A E} {D : Finset E}
    {C : E → Palette} {e : E} {P : Palette} {a b : A}

private def add (C : E → Palette) (e : E) (P : Palette) : E → Palette :=
  fun f => if f = e then P else C f

private theorem hit_card (he : e ∉ D) (ha : e ∈ H.row a) :
    (hits H (insert e D) a).card = (hits H D a).card + 1 := by
  rw [hits,inter_insert_of_mem ha,card_insert_of_notMem (by simp [he])]
  rfl

private theorem old_hits (ha : e ∉ H.row a) :
    hits H (insert e D) a = hits H D a := inter_insert_of_notMem ha

private theorem old_colors (he : e ∉ D) :
    missing H D (add C e P) a = missing H D C a := by
  ext k
  rw [mem_missing,mem_missing]
  have h (f : E) (hf : f ∈ hits H D a) : add C e P f = C f := by
    have hn : f ≠ e := fun h => he (h ▸ (mem_inter.mp hf).2)
    simp [add,hn]
  exact ⟨fun h' f hf => h f hf ▸ h' f hf,fun h' f hf => by rw [h f hf]; exact h' f hf⟩

private theorem new_missing (he : e ∉ D) (ha : e ∈ H.row a) :
    missing H (insert e D) (add C e P) a = missing H D C a \ P := by
  rw [← old_colors (C := C) (P := P) (a := a) (H := H) he]
  ext k
  simp only [mem_missing,mem_sdiff,hits,inter_insert_of_mem ha,forall_mem_insert]
  rw [and_comm]
  simp [add]

private theorem old_missing (he : e ∉ D) (ha : e ∉ H.row a) :
    missing H (insert e D) (add C e P) a = missing H D C a := by
  rw [← old_colors (C := C) (P := P) (a := a) (H := H) he]
  simp only [missing,old_hits ha]

private theorem Choice.overlap_new (hc : Choice H D C e P) (he : e ∉ D)
    {f : E} (ha : Special H a) (hb : Special H b) (hneq : a ≠ b)
    (hfa : f ∈ H.row a) (hfb : f ∈ H.row b) (hf : f ∉ insert e D)
    (h1 : (hits H (insert e D) a).card = 1) (h2 : (hits H (insert e D) b).card = 1)
    (hea : e ∈ H.row a) :
    (missing H (insert e D) (add C e P) a ∩ missing H (insert e D) (add C e P) b).Nonempty := by
  have hne : f ≠ e := fun h => hf (h ▸ mem_insert_self _ _)
  have heb : e ∉ H.row b := fun h => hne
    (H.matching a b b f e ha hb hb hneq hneq hfa hfb hea h)
  rw [hit_card he hea] at h1
  have h0 : (hits H D a).card = 0 := by omega
  rw [old_hits heb] at h2
  obtain ⟨k,hk⟩ := hc.reserve a b ⟨ha,hb,hneq,hea,h0,h2,f,hfa,hfb,hne⟩
  rw [new_missing he hea,old_missing he heb,missing_zero h0]
  exact ⟨k,mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hk).2⟩,(mem_sdiff.mp hk).1⟩⟩

private theorem Good.step (h : Good H D C) (he : e ∉ D) (hc : Choice H D C e P) :
    Good H (insert e D) (add C e P) := by
  constructor
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · simpa [add] using hc.card
    · have hne : f ≠ e := fun heq => he (heq ▸ hf)
      simpa [add,hne] using h.colors f hf
  · intro a h1
    by_cases ha : e ∈ H.row a
    · rw [hit_card he ha] at h1
      rw [new_missing he ha,missing_zero (by omega),card_sdiff,inter_univ,card_fin,hc.card]
    · rw [old_hits ha] at h1
      rw [old_missing he ha,h.one a h1]
  · intro a h2
    by_cases ha : e ∈ H.row a
    · rw [hit_card he ha] at h2
      rw [new_missing he ha]
      exact hc.ordinary a ha (by omega)
    · rw [old_hits ha] at h2
      rw [old_missing he ha]
      exact h.two a h2
  · intro a h3
    by_cases ha : e ∈ H.row a
    · rw [hit_card he ha] at h3
      rw [new_missing he ha,sdiff_eq_empty_iff_subset]
      by_cases h2 : (hits H D a).card = 2
      · exact hc.forced a ha h2
      · rw [h.three a (by omega)]
        exact empty_subset _
    · rw [old_hits ha] at h3
      rw [old_missing he ha,h.three a h3]
  · intro a hs h2
    by_cases ha : e ∈ H.row a
    · rw [hit_card he ha] at h2
      rw [new_missing he ha,sdiff_eq_empty_iff_subset]
      exact hc.special a ha hs (by omega)
    · rw [old_hits ha] at h2
      rw [old_missing he ha,h.done a hs h2]
  · intro a b f ha hb hn hfa hfb hf h1 h2
    by_cases hea : e ∈ H.row a
    · exact hc.overlap_new he ha hb hn hfa hfb hf h1 h2 hea
    by_cases heb : e ∈ H.row b
    · rw [inter_comm]
      exact hc.overlap_new he hb ha hn.symm hfb hfa hf h2 h1 heb
    rw [old_hits hea] at h1
    rw [old_hits heb] at h2
    rw [old_missing he hea,old_missing he heb]
    exact h.overlap a b f ha hb hn hfa hfb (fun h => hf (mem_insert_of_mem h)) h1 h2

private theorem partial_coloring (H : System A E) (D : Finset E) :
    ∃ C, Good H D C := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : D.Nonempty
    · obtain ⟨e,he,hmax⟩ := D.exists_max_image H.rank h
      obtain ⟨C,hC⟩ := ih (D.erase e) (erase_ssubset he)
      have hn := notMem_erase e D
      obtain ⟨P,hP⟩ := hC.choose hn (fun f hf => hmax f (mem_erase.mp hf).2)
      exact ⟨_,by simpa only [insert_erase he] using hC.step hn hP⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => ∅,by constructor <;> simp [hits]⟩

/-- Each label receives five colors and each row sees all eight colors. -/
theorem System.color [Fintype E] (H : System A E) :
    ∃ C : E → Palette, (∀ e, (C e).card = 5) ∧
      ∀ a (k : Fin 8), ∃ e ∈ H.row a, k ∈ C e := by
  obtain ⟨C,h⟩ := partial_coloring H univ
  refine ⟨C,fun e => h.colors e (mem_univ _),?_⟩
  intro a k
  have hh : hits H univ a = H.row a := inter_univ _
  have hempty : missing H univ C a = ∅ := by
    by_cases hs : (H.row a).card = 2
    · exact h.done a hs (by rwa [hh])
    · have := H.enough a
      exact h.three a (by rw [hh]; omega)
  by_contra hn
  have hk : k ∈ missing H univ C a :=
    mem_missing.mpr (fun f hf hk => hn ⟨f,hh ▸ hf,hk⟩)
  rw [hempty] at hk
  exact notMem_empty _ hk

end MAP.Weighted.Coloring
