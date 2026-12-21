/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ForestCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Free path endpoints at the minimum cut LP value

Equality in the degree bound forces zero excess at every vertex.
Inside each free component the sum of the free degrees is twice the
number of labels. Consequently a nonsingleton component has exactly two
vertices of degree one and every other vertex has degree two.
-/

@[expose] public section
namespace MAP.Forest

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype F] [Fintype V] [DecidableEq V]
    {G : Network V F E} {K : Finset V} {u v w : V}

theorem singleton_cut {I : Type} [Fintype I] (p : I → Sym2 V)
    (hl : ∀ i, ¬ (p i).IsDiag) (v : V) :
    edgeCut p {v} = incidence p v := by
  ext i
  rw [mem_edgeCut,mem_incidence]
  constructor
  · rintro ⟨a,ha,b,_,h⟩
    rw [mem_singleton] at ha
    exact ⟨by rw [h,← ha]; exact Sym2.mem_mk_left ..,hl i⟩
  · rintro ⟨h,hn⟩
    obtain ⟨w,hw⟩ := Sym2.mem_iff_exists.mp h
    refine ⟨v,mem_singleton_self _,w,mem_compl.mpr ?_,hw⟩
    rw [hw,Sym2.mk_isDiag_iff] at hn
    exact fun h => hn (mem_singleton.mp h).symm

/-- Count both endpoints of an internal label and the one endpoint of
a crossing label in a set. -/
theorem degree_sum (G : Network V F E) (S : Finset V) :
    ∑ v ∈ S, degree G v = 2 * (edges G S).card + (edgeCut G.free S).card := by
  classical
  have hd (v : V) : degree G v = ∑ f, if v ∈ G.free f then 1 else 0 := by
    simp [degree,incidence,G.free_loopless]
  have hc (A : Finset F) : A.card = ∑ f, if f ∈ A then 1 else 0 := by simp
  simp_rw [hd]
  rw [sum_comm,hc (edges G S),hc (edgeCut G.free S),mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  obtain ⟨a,b,he⟩ : ∃ a b, G.free f = s(a,b) := by
    obtain ⟨a,b⟩ := G.free f
    exact ⟨a,b,rfl⟩
  have hne : a ≠ b := by simpa [he,Sym2.mk_isDiag_iff] using G.free_loopless f
  have hcount (v : V) : (if v ∈ G.free f then 1 else 0 : ℕ) =
      (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
    simp only [he,Sym2.mem_iff]
    grind
  have hinside : f ∈ edges G S ↔ a ∈ S ∧ b ∈ S := by
    rw [mem_edges,he]
    simp [Sym2.mem_iff]
  have hcross : f ∈ edgeCut G.free S ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
    rw [mem_edgeCut,he]
    simp only [mem_compl,Sym2.eq_iff]
    constructor
    · rintro ⟨x,hx,y,hy,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact .inl ⟨hx,hy⟩
      · exact .inr ⟨hx,hy⟩
    · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
      · exact ⟨a,ha,b,hb,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨b,hb,a,ha,.inr ⟨rfl,rfl⟩⟩
  simp only [hcount,sum_add_distrib,sum_ite_eq,hinside,hcross]
  grind

theorem part_cut_empty (hK : K ∈ parts G) : edgeCut G.free K = ∅ := by
  apply eq_empty_of_forall_notMem
  intro f hf
  obtain ⟨a,ha,b,hb,he⟩ := mem_edgeCut.mp hf
  exact (mem_compl.mp hb) (part_closed hK ha he)

theorem IsForest.degree_part (h : IsForest G) (hK : K ∈ parts G) :
    (∑ v ∈ K, degree G v) + 2 = 2 * K.card := by
  rw [degree_sum,part_cut_empty hK,card_empty]
  have := h _ hK
  omega

theorem IsForest.count (h : IsForest G) :
    Fintype.card F + (parts G).card = Fintype.card V := by
  classical
  have hs : (∑ K ∈ parts G, ((∑ v ∈ K, degree G v) + 2)) =
      ∑ K ∈ parts G, 2 * K.card := sum_congr rfl fun _ => h.degree_part
  have hall : edges G univ = univ := eq_univ_of_forall (fun _ =>
    mem_edges.mpr fun _ _ => mem_univ _)
  have he : edgeCut G.free univ = ∅ := by
    ext f
    simp [mem_edgeCut]
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at hs
  have h1 := sum_biUnion (parts_pairwise G) (f := degree G)
  have h2 := card_biUnion (parts_pairwise G)
  simp only [id_eq,parts_cover] at h1 h2
  rw [← h1,← h2,degree_sum,hall,he,card_univ,card_univ,card_empty] at hs
  simp only [Nat.cast_id] at hs
  omega

section LP

variable [Fintype E] {x : E → ℝ}

theorem zero_excess (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (hval : ∑ e, x e = (Fintype.card V : ℝ) - Fintype.card F) (v : V) :
    G.excess x v = 0 := by
  have h := G.sum_excess x
  rw [hval,sub_self] at h
  exact (sum_eq_zero_iff_of_nonneg (fun a _ => G.excess_nonneg n hx.2 a)).mp h v (mem_univ _)

theorem degree_tight (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (hval : ∑ e, x e = (Fintype.card V : ℝ) - Fintype.card F) (v : V) :
    (degree G v : ℝ) + (∑ e ∈ incidence G.paid v, x e) = 2 := by
  have hz := zero_excess n hx hval v
  rwa [Network.excess,singleton_cut _ G.free_loopless,singleton_cut _ G.paid_loopless,
    sub_eq_zero] at hz

theorem positive_terminal (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (hval : ∑ e, x e = (Fintype.card V : ℝ) - Fintype.card F)
    {e : E} (he : 0 < x e) (hv : v ∈ G.paid e) : v ∈ terminals G := by
  have ht := degree_tight n hx hval v
  have hp : 0 < ∑ e ∈ incidence G.paid v, x e :=
    he.trans_le (single_le_sum (fun e _ => (hx.1 e).1)
      (mem_incidence.mpr ⟨hv,G.paid_loopless e⟩))
  have hr : (degree G v : ℝ) < 2 := by linarith only [ht,hp]
  have hd : degree G v < 2 := by exact_mod_cast hr
  exact mem_terminals.mpr (by omega)

theorem IsForest.pathForest (h : IsForest G) (n : 2 ≤ Fintype.card V) (hx : G.LPFeasible x)
    (hval : ∑ e, x e = (Fintype.card V : ℝ) - Fintype.card F) : PathForest G := by
  refine ⟨h,fun v => ?_⟩
  have ht := degree_tight n hx hval v
  have hp : 0 ≤ ∑ e ∈ incidence G.paid v, x e := sum_nonneg fun e _ => (hx.1 e).1
  have hr : (degree G v : ℝ) ≤ 2 := by linarith only [ht,hp]
  exact_mod_cast hr

end LP

theorem part_degree_pos (hK : K ∈ parts G) (h2 : K.card ≠ 1) (hu : u ∈ K) :
    1 ≤ degree G u := by
  have hn : ¬ K ⊆ {u} := by
    intro hs
    have := card_le_card hs
    rw [card_singleton] at this
    have := card_pos.mpr (part_nonempty hK)
    omega
  obtain ⟨v,hv,hv'⟩ := not_subset.mp hn
  obtain ⟨f,hf,_⟩ := split_exits hK {u} hu hv (mem_singleton_self _) hv'
  rw [singleton_cut _ G.free_loopless] at hf
  exact card_pos.mpr ⟨f,hf⟩

theorem IsForest.singleton_degree (h : IsForest G) (hK : K ∈ parts G)
    (h1 : K.card = 1) (hu : u ∈ K) : degree G u = 0 := by
  have hs : K = {u} := eq_of_subset_of_card_le (singleton_subset_iff.mpr hu)
    (by rw [h1,card_singleton]) |>.symm
  have hc := h.degree_part hK
  rw [h1,hs,sum_singleton] at hc
  omega

namespace PathForest

variable (h : PathForest G)
include h

theorem ends_card (hK : K ∈ parts G) :
    (ends G K).card = if K.card = 1 then 1 else 2 := by
  by_cases h1 : K.card = 1
  · have hs : K ⊆ terminals G := fun v hv =>
      mem_terminals.mpr (by rw [h.1.singleton_degree hK h1 hv]; decide)
    rw [ends,inter_eq_left.mpr hs,h1,ite_eq_left rfl]
  have hsum : (∑ v ∈ K, (degree G v + if v ∈ terminals G then 1 else 0)) = ∑ _v ∈ K, 2 := by
    refine sum_congr rfl fun v hv => ?_
    have := h.2 v
    have := part_degree_pos hK h1 hv
    simp only [mem_terminals]
    split <;> omega
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,sum_const,smul_eq_mul] at hsum
  simp only [Nat.cast_id] at hsum
  rw [ite_eq_right h1,ends]
  have := h.1.degree_part hK
  omega

theorem ends_nonempty (hK : K ∈ parts G) : (ends G K).Nonempty := by
  rw [← card_pos,h.ends_card hK]
  split <;> decide

omit h in
theorem terminal_degree (hK : K ∈ parts G) (h2 : K.card ≠ 1) (hu : u ∈ ends G K) :
    degree G u = 1 :=
  le_antisymm (mem_terminals.mp (mem_ends.mp hu).2) (part_degree_pos hK h2 (mem_ends.mp hu).1)

/-- A cut avoiding every terminal has positive even free capacity. -/
theorem no_terminals (S : Finset V) (hne : S.Nonempty) (hd : Disjoint S (terminals G)) :
    2 ≤ (edgeCut G.free S).card := by
  obtain ⟨u,hu⟩ := hne
  obtain ⟨K,hK,huK⟩ := part_exists G u
  obtain ⟨v,hv⟩ := h.ends_nonempty hK
  obtain ⟨hvK,hvT⟩ := mem_ends.mp hv
  obtain ⟨f,hf,_⟩ := split_exits hK S huK hvK hu (disjoint_right.mp hd hvT)
  have hpos := card_pos.mpr (show (edgeCut G.free S).Nonempty from ⟨f,hf⟩)
  have hdeg : (∑ v ∈ S, degree G v) = ∑ _v ∈ S, 2 := by
    refine sum_congr rfl fun v hv => ?_
    have hn := disjoint_left.mp hd hv
    rw [mem_terminals] at hn
    have := h.2 v
    omega
  rw [degree_sum,sum_const,smul_eq_mul] at hdeg
  omega

end PathForest

theorem unique_terminal (G : Network V F E) (hforest : IsForest G)
    (hdeg : ∀ v, degree G v ≤ 2) {u v w : V} (hu : u ∈ terminals G) (hv : v ∈ terminals G)
    (hw : w ∈ terminals G) (huv : u ≠ v) (huw : u ≠ w)
    (hc : (graph G).Reachable u v) (hc' : (graph G).Reachable u w) : v = w := by
  obtain ⟨K,hK,huK,hvK⟩ := (same_part_iff G _ _).mpr hc
  obtain ⟨L,hL,huL,hwL⟩ := (same_part_iff G _ _).mpr hc'
  have he := part_unique hK hL huK huL
  subst L
  have hp : PathForest G := ⟨hforest,hdeg⟩
  have hs : ({u,v} : Finset V) = ends G K := by
    apply eq_of_subset_of_card_le
    · exact insert_subset (mem_ends.mpr ⟨huK,hu⟩)
        (singleton_subset_iff.mpr (mem_ends.mpr ⟨hvK,hv⟩))
    · rw [hp.ends_card hK,card_pair huv]
      split <;> decide
  have hw' : w ∈ ends G K := mem_ends.mpr ⟨hwL,hw⟩
  rw [← hs,mem_insert,mem_singleton] at hw'
  exact (hw'.resolve_left huw.symm).symm

end MAP.Forest
