/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Hall

/-!
# Prescribing a separator edge

A minimal qualifying set F lets us assign a specified vertex b of F to
a specified adjacent component confined to F. Outside F all assignments
of the previous matching are retained.
-/

@[expose] public section

namespace MAP.Separator
open Finset

variable {A D : Type*} [DecidableEq A] [DecidableEq D]
    {family : Finset D} {N : D → Finset A} {F B : Finset A}

/-- Reserve an adjacent pair inside the minimal qualifying set and assign
the remaining vertices using the surplus in Hall's inequality. -/
theorem Minimal.assign_prescribed (h : Minimal family N F)
    (b : ↥F) (d : ↥(confined family N F)) (hbd : b.val ∈ N d.val) :
    ∃ g : ↥F → ↥(confined family N F), Function.Injective g ∧
      (∀ a, a.val ∈ N (g a).val) ∧ g b = d := by
  obtain ⟨f,hf,hassign⟩ := h.assign_avoiding b.property d.val
  let k (a : ↥F) (hne : a ≠ b) : ↥(F.erase b.val) :=
    ⟨a.val, mem_erase.mpr ⟨fun he => hne (Subtype.ext he), a.property⟩⟩
  let g (a : ↥F) : ↥(confined family N F) :=
    if h : a = b then d else ⟨f (k a h), (hassign (k a h)).1⟩
  have gb : g b = d := dite_eq_left rfl
  have avoid (a : ↥F) (hne : a ≠ b) : g a ≠ d := by
    rw [show g a = _ from dite_eq_right hne]
    exact fun he => (hassign (k a hne)).2.2 (congrArg Subtype.val he)
  refine ⟨g, ?_, ?_, gb⟩
  · intro a a' he
    by_cases ha : a = b
    · subst a
      rw [gb] at he
      symm
      by_contra hn
      exact avoid a' hn he.symm
    by_cases ha' : a' = b
    · subst a'
      rw [gb] at he
      exact False.elim (avoid a ha he)
    have he' : f (k a ha) = f (k a' ha') := by
      simpa only [g, dite_eq_right ha, dite_eq_right ha'] using congrArg Subtype.val he
    exact Subtype.ext (congrArg (fun x : ↥(F.erase b.val) => x.val) (hf he'))
  · intro a
    by_cases ha : a = b
    · subst a
      exact gb.symm ▸ hbd
    · simpa only [g, dite_eq_right ha, k] using (hassign (k a ha)).2.1

/-- Modify only the assignments inside F. An unchanged vertex can never
use a confined component, because it is outside its neighbourhood. -/
theorem Minimal.reassign_keep (h : Minimal family N F) (_hFB : F ⊆ B)
    (f : ↥B → ↥family) (hf : Function.Injective f) (hN : ∀ a, a.val ∈ N (f a).val)
    (b : ↥B) (hb : b.val ∈ F) (d : ↥family) (hd : d.val ∈ confined family N F)
    (hbd : b.val ∈ N d.val) :
    ∃ g : ↥B → ↥family, Function.Injective g ∧ (∀ a, a.val ∈ N (g a).val) ∧
      g b = d ∧ ∀ a, a.val ∉ F → g a = f a := by
  obtain ⟨k,hk,hkN,hkb⟩ := h.assign_prescribed ⟨b.val,hb⟩ ⟨d.val,hd⟩ hbd
  let j : ↥(confined family N F) → ↥family :=
    fun d => ⟨d.val, (mem_filter.mp d.property).1⟩
  let g (a : ↥B) : ↥family :=
    if ha : a.val ∈ F then j (k ⟨a.val,ha⟩) else f a
  have inside {a : ↥B} (ha : a.val ∈ F) : g a = j (k ⟨a.val,ha⟩) := dite_eq_left ha
  have outside {a : ↥B} (ha : a.val ∉ F) : g a = f a := dite_eq_right ha
  have hmem (a : ↥B) : a.val ∈ N (g a).val := by
    by_cases ha : a.val ∈ F
    · rw [inside ha]
      exact hkN ⟨a.val,ha⟩
    · rw [outside ha]
      exact hN a
  have hconf (a : ↥B) : (g a).val ∈ confined family N F ↔ a.val ∈ F := by
    refine ⟨fun hc => (mem_filter.mp hc).2 (hmem a), fun ha => ?_⟩
    rw [inside ha]
    exact (k ⟨a.val,ha⟩).property
  refine ⟨g, ?_, hmem, ?_, fun _ ha => outside ha⟩
  · intro a a' he
    have hiff : a.val ∈ F ↔ a'.val ∈ F := by rw [← hconf a, ← hconf a', he]
    by_cases ha : a.val ∈ F
    · rw [inside ha, inside (hiff.mp ha)] at he
      have he' : k ⟨a.val,ha⟩ = k ⟨a'.val,hiff.mp ha⟩ :=
        Subtype.ext (congrArg (fun x : ↥family => x.val) he)
      exact Subtype.ext (congrArg (fun x : ↥F => x.val) (hk he'))
    · rw [outside ha, outside (mt hiff.mpr ha)] at he
      exact hf he
  · rw [inside hb, hkb]

/-- The prescribed component assignment for Lemma 3.1. -/
theorem Minimal.reassign (h : Minimal family N F) (hFB : F ⊆ B)
    (f : ↥B → ↥family) (hf : Function.Injective f) (hN : ∀ a, a.val ∈ N (f a).val)
    (b : ↥B) (hb : b.val ∈ F) (d : ↥family) (hd : d.val ∈ confined family N F)
    (hbd : b.val ∈ N d.val) :
    ∃ g : ↥B → ↥family, Function.Injective g ∧ (∀ a, a.val ∈ N (g a).val) ∧ g b = d := by
  obtain ⟨g,hg,hgN,hgb,_⟩ := h.reassign_keep hFB f hf hN b hb d hd hbd
  exact ⟨g,hg,hgN,hgb⟩

end MAP.Separator
