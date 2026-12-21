/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Compressing tight rank constraints

The tight sets of a supermodular lower bound form a lattice under union
and intersection. Its rows can be replaced by disjoint differences of
nested tight sets, each with integral mass.
-/

@[expose] public section
namespace MAP.Weighted.Rows
open Finset
variable {E : Type} [DecidableEq E]

def IntegralMass (x : E → ℝ) (A : Finset E) : Prop :=
  ∃ k : ℤ, ∑ e ∈ A, x e = k

def Ann (T : Finset (Finset E)) (d : E → ℝ) : Prop :=
  ∀ A ∈ T, ∑ e ∈ A, d e = 0

def Separate (T : Finset (Finset E)) : Prop :=
  ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B

/-- Descend through a maximal chain in a union/intersection closed family. -/
theorem compress (x : E → ℝ) (T : Finset (Finset E)) (B : Finset E)
    (he : ∅ ∈ T) (hb : B ∈ T) (ht : ∀ A ∈ T, A ⊆ B)
    (hc : ∀ A ∈ T, ∀ C ∈ T, A ∩ C ∈ T ∧ A ∪ C ∈ T)
    (hi : ∀ A ∈ T, IntegralMass x A) :
    ∃ U : Finset (Finset E), Separate U ∧ (∀ A ∈ U, A ⊆ B) ∧
      (∀ A ∈ U, IntegralMass x A) ∧ (∀ d, Ann U d → Ann T d) := by
  classical
  by_cases hem : B = ∅
  · refine ⟨∅,by simp [Separate],by simp,by simp,?_⟩
    intro d _ A ha
    have h : A ⊆ ∅ := by rw [← hem]; exact ht A ha
    rw [subset_empty.mp h,sum_empty]
  let sub := T.erase B
  have hn : sub.Nonempty := ⟨∅,mem_erase.mpr ⟨Ne.symm hem,he⟩⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image sub card hn
  obtain ⟨hne,hat⟩ := mem_erase.mp ha
  have hab := ht A hat
  let R := T.filter fun C => C ⊆ A
  have hr (C) : C ∈ R ↔ C ∈ T ∧ C ⊆ A := mem_filter
  have hrc : ∀ C ∈ R, ∀ D ∈ R, C ∩ D ∈ R ∧ C ∪ D ∈ R := by
    intro C hC D hD
    obtain ⟨ct,ca⟩ := (hr _).mp hC
    obtain ⟨dt,da⟩ := (hr _).mp hD
    obtain ⟨i,u⟩ := hc _ ct _ dt
    exact ⟨(hr _).mpr ⟨i,inter_subset_left.trans ca⟩,
      (hr _).mpr ⟨u,union_subset ca da⟩⟩
  obtain ⟨U,hsep,hsub,hu,hann⟩ := compress x R A
    ((hr _).mpr ⟨he,empty_subset _⟩) ((hr _).mpr ⟨hat,Subset.rfl⟩)
    (fun _ h => ((hr _).mp h).2) hrc (fun C h => hi C ((hr _).mp h).1)
  have hext (C) (h : C ∈ U) : Disjoint (B \ A) C := by
    exact disjoint_left.mpr fun _ hm hc => (mem_sdiff.mp hm).2 (hsub C h hc)
  refine ⟨insert (B \ A) U,?_,?_,?_,?_⟩
  · intro C hC D hD hn
    rcases mem_insert.mp hC with rfl | huC <;> rcases mem_insert.mp hD with rfl | huD
    · exact (hn rfl).elim
    · exact hext _ huD
    · exact (hext _ huC).symm
    · exact hsep _ huC _ huD hn
  · intro C hC
    rcases mem_insert.mp hC with rfl | huC
    · exact sdiff_subset
    · exact (hsub _ huC).trans hab
  · intro C hC
    rcases mem_insert.mp hC with rfl | huC
    · obtain ⟨m,hm⟩ := hi A hat
      obtain ⟨n,hn⟩ := hi B hb
      refine ⟨n-m,?_⟩
      rw [Int.cast_sub,← hm,← hn]
      exact eq_sub_of_add_eq (sum_sdiff hab)
    · exact hu _ huC
  · intro d hd C hC
    have hz := hann d fun D hD => hd _ (mem_insert_of_mem hD)
    by_cases hca : C ⊆ A
    · exact hz _ ((hr _).mpr ⟨hC,hca⟩)
    obtain ⟨hit,hut⟩ := hc A hat C hC
    have heq : A ∪ C = B := by
      by_contra hn
      have hh := hmax _ (mem_erase.mpr ⟨hn,hut⟩)
      exact hca ((eq_of_subset_of_card_le subset_union_left hh).symm ▸ subset_union_right)
    have hbd := hd _ (mem_insert_self _ _)
    have haz := hz _ ((hr _).mpr ⟨hat,Subset.rfl⟩)
    have hiz := hz _ ((hr _).mpr ⟨hit,inter_subset_left⟩)
    have h₁ := sum_union_inter (f := d) (s₁ := A) (s₂ := C)
    rw [heq] at h₁
    linarith only [h₁,hbd,haz,hiz,sum_sdiff (f := d) hab]
termination_by B.card
decreasing_by exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hab,hne⟩)

variable [Fintype E]
noncomputable def fractional (x : E → ℝ) := univ.filter (fun e => 0 < x e ∧ x e < 1)

omit [DecidableEq E] in
@[simp] theorem frac_iff {x : E → ℝ} {e : E} :
    e ∈ fractional x ↔ 0 < x e ∧ x e < 1 := by simp [fractional]

/-- An integral row cannot have exactly one fractional coordinate. -/
theorem two (x : E → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (A : Finset E)
    (hi : IntegralMass x A) (hn : (A ∩ fractional x).Nonempty) :
    2 ≤ (A ∩ fractional x).card := by
  by_contra ht
  have h1 : (A ∩ fractional x).card = 1 := by have := card_pos.mpr hn; omega
  obtain ⟨e,he⟩ := card_eq_one.mp h1
  obtain ⟨heA,hfe⟩ := mem_inter.mp (show e ∈ A ∩ fractional x by rw [he]; simp)
  have hz (u) (hu : u ∈ A.erase e) : x u = if x u = 1 then 1 else 0 := by
    obtain ⟨hne,hm⟩ := mem_erase.mp hu
    by_cases h : x u = 1
    · simp [h]
    have hn' : ¬ 0 < x u := by
      intro hp
      have hf : u ∈ A ∩ fractional x :=
        mem_inter.mpr ⟨hm,frac_iff.mpr ⟨hp,lt_of_le_of_ne (hx u).2 h⟩⟩
      rw [he] at hf
      exact hne (mem_singleton.mp hf)
    rw [ite_eq_right h]
    exact le_antisymm (le_of_not_gt hn') (hx u).1
  have hs := sum_congr rfl hz
  rw [sum_boole] at hs
  obtain ⟨k,hk⟩ := hi
  obtain ⟨hp,hq⟩ := frac_iff.mp hfe
  have hh := sum_erase_add _ x heA
  let m := ((A.erase e).filter fun u => x u = 1).card
  have hl : (m : ℝ) < k := by unfold m; linarith
  have hu : (k : ℝ) < (m : ℝ) + 1 := by unfold m; linarith
  have hl' : (m : ℤ) < k := by exact_mod_cast hl
  have hu' : k < (m : ℤ) + 1 := by exact_mod_cast hu
  omega

end MAP.Weighted.Rows
