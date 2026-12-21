/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.JoinDominantCore
public import MAP.BridgeRows
import MAP.EvenCuts
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Extracting a join from a set that hits every odd cut

Each label of a minimal hitting set has an odd witness cut containing
no other selected label. Taking the symmetric difference with that
witness removes a single crossing and reverses the parity of the shore.
-/

@[expose] public section
namespace MAP.Join

open Finset Cslib.Multigraph MAP.BridgeRank
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : E → Sym2 V) (T : Finset V)

theorem xor_parity {α : Type} [DecidableEq α] (S R T : Finset α) :
    (xorShore S R ∩ T).card % 2 = ((S ∩ T).card + (R ∩ T).card) % 2 := by
  let A := S ∩ T
  let B := R ∩ T
  have he : xorShore S R ∩ T = (A \ B) ∪ (B \ A) := by
    ext x
    simp only [A,B,xorShore,mem_inter,mem_union,mem_sdiff]
    tauto
  have h₁ : (A \ B) ∪ (A ∩ B) = A := by ext x; simp
  have h₂ : (B \ A) ∪ (A ∩ B) = B := by ext x; simp; tauto
  have h₃ : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  have h₄ : Disjoint (A \ B) (A ∩ B) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).2
  have h₅ : Disjoint (B \ A) (A ∩ B) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_inter.mp k).1
  rw [he,card_union_of_disjoint h₃]
  change _ = (A.card + B.card) % 2
  have h := card_union_of_disjoint h₄
  have k := card_union_of_disjoint h₅
  rw [h₁] at h
  rw [h₂] at k
  omega

theorem cut_xor (S R : Finset V) :
    edgeCut G (xorShore S R) = xorShore (edgeCut G S) (edgeCut G R) := by
  ext i
  obtain ⟨a,b,he⟩ : ∃ a b, G i = s(a,b) := by
    obtain ⟨a,b⟩ := G i
    exact ⟨a,b,rfl⟩
  simp only [xorShore,EvenCuts.mem_cut_of_eq he,mem_union,mem_sdiff]
  grind

/-- Cut form of the degree parity condition, also for multigraphs with loops. -/
theorem IsJoin.odd {G : E → Sym2 V} {T : Finset V} {J : Finset E}
    (hj : IsJoin G T J) (S : Finset V) :
    (edgeCut G S ∩ J).card % 2 = (S ∩ T).card % 2 := by
  induction S using Finset.induction_on with
  | empty =>
    have he : edgeCut G ∅ = ∅ := by
      ext i
      simp [mem_edgeCut]
    simp [he]
  | @insert v S hv ih =>
    have he : insert v S = xorShore {v} S := by
      ext i
      simp [xorShore]
      grind
    rw [he,cut_xor,xor_parity,xor_parity]
    have h := hj v
    by_cases hmem : v ∈ T
    · have h1 : {v} ∩ T = ({v} : Finset V) := inter_eq_left.mpr (singleton_subset_iff.mpr hmem)
      rw [h1,card_singleton]
      simp only [hmem,ite_true] at h
      omega
    · have h0 : {v} ∩ T = (∅ : Finset V) := by ext x; simp; grind
      rw [h0,card_empty]
      rw [ite_eq_right_iff.mpr (fun k => (hmem k).elim)] at h
      omega

private theorem parity (J : Finset E) (hj : Hit G T J)
    (hw : ∀ e ∈ J, ∃ R : Finset V, (R ∩ T).card % 2 = 1 ∧ edgeCut G R ∩ J = {e})
    (S : Finset V) : (edgeCut G S ∩ J).card % 2 = (S ∩ T).card % 2 := by
  suffices h : ∀ n : ℕ, ∀ U : Finset V, (edgeCut G U ∩ J).card = n →
      n % 2 = (U ∩ T).card % 2 from h _ S rfl
  intro n
  induction n with
  | zero =>
    intro U hu
    by_contra hn
    have hh := card_pos.mpr (hj U (by omega))
    omega
  | succ n ih =>
    intro U hu
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (edgeCut G U ∩ J).card by omega)
    obtain ⟨R,hr,hc⟩ := hw e (mem_inter.mp he).2
    have hd : edgeCut G (xorShore U R) ∩ J = (edgeCut G U ∩ J).erase e := by
      rw [cut_xor]
      ext i
      have hh := iff_of_eq (congrArg (fun A => i ∈ A) hc)
      simp only [xorShore,mem_union,mem_sdiff,mem_erase,mem_inter,mem_singleton] at he hh ⊢
      grind
    have h := ih (xorShore U R) (by rw [hd,card_erase_of_mem he,hu]; omega)
    rw [xor_parity] at h
    omega

theorem extract (J : Finset E) (hj : Hit G T J) : ∃ K ⊆ J, IsJoin G T K := by
  classical
  let F := J.powerset.filter (Hit G T)
  obtain ⟨K,hk,hmin⟩ := F.exists_min_image card ⟨J,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hj⟩⟩
  obtain ⟨hsub,hh⟩ := mem_filter.mp hk
  replace hsub := mem_powerset.mp hsub
  have hw (e) (he : e ∈ K) : ∃ R : Finset V, (R ∩ T).card % 2 = 1 ∧ edgeCut G R ∩ K = {e} := by
    have hn : ¬Hit G T (K.erase e) := fun h =>
      (card_erase_lt_of_mem he).not_ge (hmin _ (mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub),h⟩))
    unfold Hit at hn
    push Not at hn
    obtain ⟨R,hr,hzero⟩ := hn
    refine ⟨R,hr,?_⟩
    obtain ⟨f,hf⟩ := hh R hr
    have unique (i) (hi : i ∈ edgeCut G R ∩ K) : i = e := by
      by_contra hn
      have h : i ∈ edgeCut G R ∩ K.erase e := mem_inter.mpr
        ⟨(mem_inter.mp hi).1,mem_erase.mpr ⟨hn,(mem_inter.mp hi).2⟩⟩
      rw [hzero] at h
      exact notMem_empty _ h
    rw [← unique f hf]
    ext i
    rw [mem_singleton]
    exact ⟨fun hi => (unique i hi).trans (unique f hf).symm,fun he => he.symm ▸ hf⟩
  refine ⟨K,hsub,fun v => ?_⟩
  rw [parity G T K hh hw]
  by_cases hv : v ∈ T
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr hv),card_singleton,ite_eq_left hv]
  · have h0 : {v} ∩ T = (∅ : Finset V) := by ext x; simp; grind
    simp [h0,hv]

end MAP.Join
