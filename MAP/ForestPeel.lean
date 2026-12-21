/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestParameters
public import MAP.Repair
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Saving repairs at unoccupied degree-two vertices

We can account for suppression directly on the original labels. If a
degree-two vertex meets no paid edge, toggling it in a deficient cut
moves the deficiency between its two free labels. A boundary edge of
the remaining vertices lets us omit one repair per such vertex.
-/

@[expose] public section
namespace MAP.Forest

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [DecidableEq V]
    {G : Network V F E} {K : Finset V}

theorem IsForest.has_terminal (h : IsForest G) (hK : K ∈ parts G) :
    ∃ a ∈ K, a ∈ terminals G := by
  by_contra! hnone
  have hd : (∑ _v ∈ K, 2 : ℕ) ≤ ∑ v ∈ K, degree G v := by
    refine sum_le_sum fun v hv => ?_
    have := mt mem_terminals.mpr (hnone v hv)
    omega
  rw [sum_const,smul_eq_mul] at hd
  have := h.degree_part hK
  omega

/-- At most one label per component is kept in the free matching. -/
def OneKept (G : Network V F E) (B : Finset F) : Prop :=
  ∀ K ∈ parts G, ∀ f ∈ edges G K, ∀ g ∈ edges G K, f ∉ B → g ∉ B → f = g

private theorem boundary {C : Finset V} {B : Finset F} (h : IsForest G)
    (hb : OneKept G B) (hc : ∀ v ∈ C, degree G v = 2) (hn : C.Nonempty) :
    ∃ f ∈ B, ∃ u ∈ C, ∃ v ∉ C, G.free f = s(u,v) := by
  classical
  obtain ⟨x,hx⟩ := hn
  obtain ⟨K,hK,hxK⟩ := part_exists G x
  obtain ⟨a,ha,hat⟩ := h.has_terminal hK
  let S := K ∩ C
  have ha' : a ∉ S := by
    intro hs
    have := mem_terminals.mp hat
    rw [hc _ (mem_inter.mp hs).2] at this
    omega
  obtain ⟨f,hf,_⟩ := split_exits hK S hxK ha (mem_inter.mpr ⟨hxK,hx⟩) ha'
  have hn := card_pos.mpr (show (edgeCut G.free S).Nonempty from ⟨f,hf⟩)
  have he : (∑ v ∈ S, degree G v) = ∑ _v ∈ S, 2 := by
    exact sum_congr rfl fun v hv => hc v (mem_inter.mp hv).2
  rw [degree_sum,sum_const,smul_eq_mul] at he
  have hcard : ¬ (edgeCut G.free S).card ≤ 1 := by omega
  have ends (i) (hi : i ∈ edgeCut G.free S) :
      i ∈ edges G K ∧ ∃ u ∈ C, ∃ v ∉ C, G.free i = s(u,v) := by
    obtain ⟨u,hu,v,hv,he⟩ := mem_edgeCut.mp hi
    obtain ⟨huK,huC⟩ := mem_inter.mp hu
    exact ⟨edge_mem_of_incident hK huK (by rw [he]; exact Sym2.mem_mk_left ..),
      u,huC,v,fun hvC => mem_compl.mp hv (mem_inter.mpr ⟨part_closed hK huK he,hvC⟩),he⟩
  by_contra hnone
  apply hcard
  apply card_le_one.mpr
  intro i hi j hj
  exact hb _ hK _ (ends i hi).1 _ (ends j hj).1
    (fun h => hnone ⟨i,h,(ends i hi).2⟩) (fun h => hnone ⟨j,h,(ends j hj).2⟩)

private theorem toggle {I : Type} [Fintype I] (p : I → Sym2 V)
    (S T : Finset V) (e : I) :
    e ∈ edgeCut p ((S \ T) ∪ (T \ S)) ↔
      ¬ (e ∈ edgeCut p S ↔ e ∈ edgeCut p T) := by
  obtain ⟨a,b,he⟩ : ∃ a b, p e = s(a,b) := by
    obtain ⟨a,b⟩ := p e
    exact ⟨a,b,rfl⟩
  have cross (A : Finset V) : e ∈ edgeCut p A ↔ (a ∈ A ∧ b ∉ A) ∨ (b ∈ A ∧ a ∉ A) := by
    simp only [mem_edgeCut,he,Sym2.eq_iff,mem_compl]
    constructor
    · rintro ⟨u,hu,v,hv,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact .inl ⟨hu,hv⟩
      · exact .inr ⟨hu,hv⟩
    · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
      · exact ⟨a,ha,b,hb,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨b,hb,a,ha,.inr ⟨rfl,rfl⟩⟩
  simp only [cross,mem_union,mem_sdiff]
  tauto

variable [Fintype E] [DecidableEq F] [DecidableEq E]

private theorem omit_repair {P : Finset E} {B : Finset F} {f : F} {u : V}
    (hp : G.Protected P (insert f B)) (hdeg : degree G u = 2)
    (hfree : u ∈ G.free f) (hpaid : ∀ e, u ∉ G.paid e)
    (hother : ∀ i ∈ B, u ∉ G.free i) : G.Protected P B := by
  intro S hs
  by_cases ok : 2 ≤ (edgeCut G.free S).card + (edgeCut G.paid S ∩ P).card
  · exact .inl ok
  obtain ⟨i,hi,hiS⟩ := (hp S hs).resolve_left ok
  rcases mem_insert.mp hi with rfl | hi
  case inr => exact .inr ⟨i,hi,hiS⟩
  have hn := card_pos.mpr (show (edgeCut G.free S).Nonempty from ⟨i,hiS⟩)
  have hsize : (edgeCut G.free S).card = 1 := by omega
  obtain ⟨g,hg⟩ := card_eq_one.mp hsize
  rw [hg] at hiS
  have he : edgeCut G.free S = {i} := by rwa [mem_singleton.mp hiS]
  let T := (S \ {u}) ∪ ({u} \ S)
  have hinc : i ∈ incidence G.free u := mem_incidence.mpr ⟨hfree,G.free_loopless _⟩
  have ht : edgeCut G.free T = (incidence G.free u).erase i := by
    ext j
    rw [toggle,he,singleton_cut _ G.free_loopless,mem_singleton,mem_erase]
    by_cases h : j = i
    · simp [h,hinc]
    · simp [h]
  have htc : (edgeCut G.free T).card = 1 := by
    rw [ht,card_erase_of_mem hinc]
    exact congrArg (fun n => n - 1) hdeg
  have htp : edgeCut G.paid T = edgeCut G.paid S := by
    ext e
    rw [toggle,singleton_cut _ G.paid_loopless,mem_incidence]
    simp [hpaid]
  have nt : IsNonTrivialCut T := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (edgeCut G.free T).card by omega)
    obtain ⟨a,ha,b,hb,_⟩ := mem_edgeCut.mp hj
    exact ⟨⟨a,ha⟩,fun h => mem_compl.mp hb (h.symm ▸ mem_univ b)⟩
  obtain ⟨j,hj,hjt⟩ := (hp T nt).resolve_left (by rw [htc,htp]; omega)
  rw [ht,mem_erase] at hjt
  exact (hother j ((mem_insert.mp hj).resolve_left hjt.1) (mem_incidence.mp hjt.2).1).elim

private theorem repair_subset (hfull : G.Feasible univ) (A B : Finset F)
    {P : Finset E} (h : G.Protected P (A ∪ B)) :
    ∃ Q : Finset E, Q.card ≤ P.card + A.card ∧ G.Protected Q B := by
  induction A using Finset.induction_on generalizing P with
  | empty => exact ⟨P,by simp,by simpa using h⟩
  | @insert f A hf ih =>
    rw [insert_union] at h
    obtain ⟨P',_,hc,hp'⟩ := G.repair_one hfull h
    obtain ⟨Q,hq,hw⟩ := ih hp'
    rw [card_insert_of_notMem hf]
    exact ⟨Q,by omega,hw⟩

private theorem peel_aux (h : IsForest G) (hfull : G.Feasible univ)
    {P : Finset E} {B : Finset F} (hb : OneKept G B) (hp : G.Protected P B)
    (C : Finset V) (hc : ∀ v ∈ C, degree G v = 2) (hn : ∀ v ∈ C, ∀ e, v ∉ G.paid e)
    (A : Finset F) (ha : ∀ v ∈ C, ∀ f ∈ B, v ∈ G.free f → f ∈ A) :
    ∃ Q : Finset E, Q.card + C.card ≤ P.card + A.card ∧ G.Protected Q (B \ A) := by
  by_cases hem : C.Nonempty
  · obtain ⟨f,hf,u,hu,v,hv,he⟩ := boundary h hb hc hem
    have hu' : u ∈ G.free f := by rw [he]; exact Sym2.mem_mk_left ..
    have hfa := ha _ hu _ hf hu'
    have ha' : ∀ w ∈ C.erase u, ∀ i ∈ B, w ∈ G.free i → i ∈ A.erase f := by
      intro w hw i hi hwi
      obtain ⟨hne,hw'⟩ := mem_erase.mp hw
      refine mem_erase.mpr ⟨?_,ha w hw' i hi hwi⟩
      rintro rfl
      rw [he] at hwi
      exact hv ((Sym2.mem_iff.mp hwi).resolve_left hne ▸ hw')
    obtain ⟨Q,hq,hq'⟩ := peel_aux h hfull hb hp (C.erase u)
      (fun w hw => hc w (mem_erase.mp hw).2) (fun w hw => hn w (mem_erase.mp hw).2)
      (A.erase f) ha'
    have heq : B \ A.erase f = insert f (B \ A) := by
      ext i
      by_cases hi : i = f
      · simp [hi,hf]
      · simp [hi]
    rw [heq] at hq'
    rw [card_erase_of_mem hu,card_erase_of_mem hfa] at hq
    have := card_pos.mpr (show A.Nonempty from ⟨f,hfa⟩)
    refine ⟨Q,by omega,omit_repair hq' (hc _ hu) hu' (hn _ hu) ?_⟩
    intro i hi hui
    exact (mem_sdiff.mp hi).2 (ha _ hu _ (mem_sdiff.mp hi).1 hui)
  · rw [not_nonempty_iff_eq_empty.mp hem,card_empty]
    have hprot : G.Protected P (A ∪ (B \ A)) := by
      intro S hs
      rcases hp S hs with hgood | ⟨f,hf,hfs⟩
      · exact .inl hgood
      right
      by_cases hfa : f ∈ A
      · exact ⟨f,mem_union_left _ hfa,hfs⟩
      exact ⟨f,mem_union_right _ (mem_sdiff.mpr ⟨hf,hfa⟩),hfs⟩
    exact repair_subset hfull A _ hprot
termination_by C.card
decreasing_by exact card_erase_lt_of_mem hu

theorem peel (h : IsForest G) (hfull : G.Feasible univ)
    {P : Finset E} {B : Finset F} (hb : OneKept G B) (hp : G.Protected P B)
    (C : Finset V) (hc : ∀ v ∈ C, degree G v = 2) (hn : ∀ v ∈ C, ∀ e, v ∉ G.paid e) :
    ∃ Q : Finset E, G.Feasible Q ∧ Q.card + C.card ≤ P.card + B.card := by
  obtain ⟨Q,hq,hq'⟩ := peel_aux h hfull hb hp C hc hn B (fun _ _ _ hf _ => hf)
  exact ⟨Q,fun S hS => by simpa using hq' S hS,hq⟩

end MAP.Forest
