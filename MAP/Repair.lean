/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
import Mathlib.Tactic.Tauto

/-!
# Repair at the original endpoints

A deficient cut is allowed only if it separates a specified free edge.
Two deficient cuts separating the same free edge induce the same paid cut.
Consequently one additional label per specified free edge suffices.
-/

@[expose] public section
namespace MAP
open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]

private theorem cut_pair_iff {I : Type} [Fintype I] (ends : I → Sym2 V) (S : Finset V)
    (e : I) {a b : V} (hab : ends e = s(a,b)) :
    e ∈ edgeCut ends S ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
  simp only [mem_edgeCut, hab, Sym2.eq_iff, mem_compl]
  constructor
  · rintro ⟨v,hv,w,hw,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact Or.inl ⟨hv,hw⟩
    · exact Or.inr ⟨hv,hw⟩
  · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
    · exact ⟨a,ha,b,hb,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b,hb,a,ha,Or.inr ⟨rfl,rfl⟩⟩

private theorem cut_xor {I : Type} [Fintype I] (ends : I → Sym2 V) (S T : Finset V)
    (e : I) :
    e ∈ edgeCut ends ((S \ T) ∪ (T \ S)) ↔
      ¬ (e ∈ edgeCut ends S ↔ e ∈ edgeCut ends T) := by
  obtain ⟨a,b,hab⟩ : ∃ a b, ends e = s(a,b) := by
    obtain ⟨a,b⟩ := ends e
    exact ⟨a,b,rfl⟩
  simp only [cut_pair_iff ends _ e hab, mem_union, mem_sdiff]
  tauto

namespace Network
variable (G : Network V F E)

/-- On every deficient cut at least one free edge from B crosses. -/
def Protected (P : Finset E) (B : Finset F) : Prop :=
  ∀ S : Finset V, IsNonTrivialCut S →
    2 ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ P).card ∨
      ∃ f ∈ B, f ∈ edgeCut G.free S

omit [DecidableEq F] in
theorem protected_mono {P Q : Finset E} {B : Finset F}
    (h : G.Protected P B) (hp : P ⊆ Q) : G.Protected Q B := by
  intro S hs
  exact (h S hs).imp_left fun a => a.trans (Nat.add_le_add_left
    (card_le_card (inter_subset_inter_left hp)) _)

omit [DecidableEq F] in
private theorem same_paid_cut {P : Finset E} {B : Finset F}
    (h : G.Protected P B) (S T : Finset V)
    (hf : edgeCut G.free S = edgeCut G.free T)
    (hs : edgeCut G.paid S ∩ P = ∅) (ht : edgeCut G.paid T ∩ P = ∅) :
    edgeCut G.paid S = edgeCut G.paid T := by
  let R := (S \ T) ∪ (T \ S)
  have nofree : edgeCut G.free R = ∅ := by
    ext f
    simp [R, cut_xor, hf]
  have nopaid : edgeCut G.paid R ∩ P = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hr,hep⟩ := mem_inter.mp he
    apply (cut_xor _ S T e).mp hr
    constructor
    · intro heS
      exact False.elim (notMem_empty e (hs ▸ mem_inter.mpr ⟨heS,hep⟩))
    · intro heT
      exact False.elim (notMem_empty e (ht ▸ mem_inter.mpr ⟨heT,hep⟩))
  have trivial : ¬ IsNonTrivialCut R := by
    intro hR
    have hh := h R hR
    simp [nofree,nopaid] at hh
  have empty : edgeCut G.paid R = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨a,ha,b,hb,_⟩ := mem_edgeCut.mp he
    exact trivial ⟨⟨a,ha⟩, fun hR => (mem_compl.mp hb) (hR ▸ mem_univ b)⟩
  ext e
  by_contra hn
  have he := (cut_xor G.paid S T e).mpr hn
  exact notMem_empty e (empty ▸ he)

omit [DecidableEq F] in
private theorem sole_free {P : Finset E} {f : F} {S : Finset V} (hf : f ∈ edgeCut G.free S)
    (hbad : ¬ 2 ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ P).card) :
    edgeCut G.free S = {f} ∧ edgeCut G.paid S ∩ P = ∅ := by
  have hp := card_pos.mpr (show (edgeCut G.free S).Nonempty from ⟨f,hf⟩)
  have hc : (edgeCut G.free S).card = 1 := by omega
  obtain ⟨g,hg⟩ := card_eq_one.mp hc
  rw [hg] at hf
  rw [mem_singleton.mp hf]
  exact ⟨hg,card_eq_zero.mp (by omega)⟩

/-- Process one possible restored bridge, repairing all its deficient shores at once. -/
theorem repair_one {P : Finset E} {B : Finset F} {f : F} (hfull : G.Feasible univ)
    (h : G.Protected P (insert f B)) :
    ∃ Q : Finset E, P ⊆ Q ∧ Q.card ≤ P.card + 1 ∧ G.Protected Q B := by
  by_cases hex : ∃ S, IsNonTrivialCut S ∧ f ∈ edgeCut G.free S ∧
      ¬ 2 ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ P).card
  · obtain ⟨S,hS,hf,hbad⟩ := hex
    obtain ⟨hsf,hsp⟩ := G.sole_free hf hbad
    have hcap := hfull S hS
    rw [hsf, card_singleton, inter_univ] at hcap
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (edgeCut G.paid S).card by omega)
    refine ⟨insert e P, subset_insert _ _, card_insert_le _ _, ?_⟩
    intro T hT
    by_cases ok : 2 ≤ (edgeCut G.free T).card + (edgeCut G.paid T ∩ P).card
    · exact .inl (ok.trans (Nat.add_le_add_left
        (card_le_card (inter_subset_inter_left (subset_insert e P))) _))
    obtain ⟨g,hg,hgt⟩ := (h T hT).resolve_left ok
    rcases mem_insert.mp hg with rfl | hg
    · obtain ⟨htf,htp⟩ := G.sole_free hgt ok
      have eq := G.same_paid_cut h S T (hsf.trans htf.symm) hsp htp
      left
      rw [htf, card_singleton, ← eq]
      have hp := card_pos.mpr (show (edgeCut G.paid S ∩ insert e P).Nonempty from
        ⟨e,mem_inter.mpr ⟨he,mem_insert_self _ _⟩⟩)
      omega
    · exact .inr ⟨g,hg,hgt⟩
  · refine ⟨P, Subset.rfl, by omega, ?_⟩
    intro S hS
    by_cases ok : 2 ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ P).card
    · exact .inl ok
    obtain ⟨g,hg,hgs⟩ := (h S hS).resolve_left ok
    rcases mem_insert.mp hg with rfl | hg
    · exact False.elim (hex ⟨S,hS,hgs,ok⟩)
    · exact .inr ⟨g,hg,hgs⟩

/-- The cut invariant bounds the total number of repairs by the number of
exceptional free labels, even if several shores witness the same bridge. -/
theorem repair {P : Finset E} {B : Finset F} (hfull : G.Feasible univ)
    (h : G.Protected P B) :
    ∃ Q : Finset E, P ⊆ Q ∧ Q.card ≤ P.card + B.card ∧ G.Feasible Q := by
  induction B using Finset.induction_on generalizing P with
  | empty =>
    refine ⟨P, Subset.rfl, by simp, fun S hS => ?_⟩
    simpa using h S hS
  | @insert f B hf ih =>
    obtain ⟨Q,hpq,hq,hb⟩ := G.repair_one hfull h
    obtain ⟨R,hqr,hr,hok⟩ := ih hb
    rw [card_insert_of_notMem hf]
    exact ⟨R, hpq.trans hqr, by omega, hok⟩

end Network
end MAP
