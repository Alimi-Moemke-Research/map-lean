/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CslibFrontier.Foundations.Combinatorics.Multigraph
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integral cut capacities and crossing tight sets

The endpoints of each labelled edge form an unordered pair. Parallel
labels are counted separately. A label with odd capacity contributes
one candidate, independently of its fixed even contribution.
-/

@[expose] public section
namespace MAP.EvenCuts

open Finset Cslib.Multigraph Cslib.WeightedCut

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : E → Sym2 V) (w : E → ℕ) (k : ℕ)

def cap (S : Finset V) : ℕ := ∑ e ∈ edgeCut G S, w e

def Safe : Prop := ∀ S : Finset V, IsNonTrivialCut S → k ≤ cap G w S

def Tight (S : Finset V) : Prop := IsNonTrivialCut S ∧ cap G w S = k

def candidates : Finset E := univ.filter (fun e => w e % 2 = 1)

/-- The four sectors are listed in cyclic order. -/
def Crossing (S T : Finset V) : Prop :=
  (S \ T).Nonempty ∧ (S ∩ T).Nonempty ∧ (T \ S).Nonempty ∧ (S ∪ T)ᶜ.Nonempty

/-- Labels joining the two sets, with either orientation of the endpoints. -/
def links (S T : Finset V) : Finset E :=
  univ.filter (fun e => ∃ a ∈ S, ∃ b ∈ T, G e = s(a,b))

def between (S T : Finset V) : ℕ := ∑ e ∈ links G S T, w e

@[simp] theorem mem_candidates {e : E} : e ∈ candidates w ↔ w e % 2 = 1 := by
  simp [candidates]

omit [Fintype V] in
theorem mem_links {S T : Finset V} {e : E} :
    e ∈ links G S T ↔ ∃ a ∈ S, ∃ b ∈ T, G e = s(a,b) :=
  mem_filter.trans (and_iff_right (mem_univ _))

omit [Fintype V] in
theorem links_comm (S T : Finset V) : links G S T = links G T S := by
  ext e
  rw [mem_links,mem_links]
  constructor <;> rintro ⟨x,hx,y,hy,he⟩ <;> exact ⟨y,hy,x,hx,he.trans Sym2.eq_swap⟩

omit [Fintype V] in
theorem between_comm (S T : Finset V) : between G w S T = between G w T S := by
  rw [between,links_comm,between]

@[simp] theorem links_compl (S : Finset V) : links G S Sᶜ = edgeCut G S := rfl
@[simp] theorem between_compl (S : Finset V) : between G w S Sᶜ = cap G w S := rfl

@[simp] theorem cap_compl (S : Finset V) : cap G w Sᶜ = cap G w S := by
  rw [cap,edgeCut_compl,cap]

@[simp] theorem cap_empty : cap G w ∅ = 0 := by
  have he : edgeCut G ∅ = ∅ := by ext; simp [mem_edgeCut]
  rw [cap,he,sum_empty]

@[simp] theorem cap_univ : cap G w univ = 0 := by
  simpa only [compl_empty,cap_empty] using cap_compl G w ∅

variable {G w k} {S T : Finset V} {e : E}

omit [Fintype V] in
theorem mem_links_of_eq {a b : V} (he : G e = s(a,b)) :
    e ∈ links G S T ↔ (a ∈ S ∧ b ∈ T) ∨ (b ∈ S ∧ a ∈ T) := by
  rw [mem_links]
  constructor
  · rintro ⟨x,hx,y,hy,hxy⟩
    rcases Sym2.eq_iff.mp (he.symm.trans hxy) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .inl ⟨hx,hy⟩
    · exact .inr ⟨hx,hy⟩
  · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
    · exact ⟨a,ha,b,hb,he⟩
    exact ⟨b,hb,a,ha,he.trans Sym2.eq_swap⟩

theorem mem_cut_of_eq {a b : V} (he : G e = s(a,b)) :
    e ∈ edgeCut G S ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
  rw [← links_compl,mem_links_of_eq he,mem_compl,mem_compl]

theorem nontrivial_compl (h : IsNonTrivialCut S) : IsNonTrivialCut Sᶜ := by
  refine ⟨?_,?_⟩
  · by_contra hn
    exact h.2 (eq_univ_of_forall (fun v => by
      by_contra hv
      exact hn ⟨v,mem_compl.mpr hv⟩))
  · obtain ⟨v,hv⟩ := h.1
    exact fun he => mem_compl.mp (he.symm ▸ mem_univ v) hv

theorem Tight.compl (h : Tight G w k S) : Tight G w k Sᶜ :=
  ⟨nontrivial_compl h.1,(cap_compl G w S).trans h.2⟩

theorem Crossing.symm (h : Crossing S T) : Crossing T S := by
  rw [Crossing,inter_comm,union_comm]
  exact ⟨h.2.2.1,h.2.1,h.1,h.2.2.2⟩


private theorem compl_laws (S T : Finset V) :
    S \ Tᶜ = S ∩ T ∧ S ∩ Tᶜ = S \ T ∧ Tᶜ \ S = (S ∪ T)ᶜ ∧ (S ∪ Tᶜ)ᶜ = T \ S := by
  refine ⟨?_,?_,?_,?_⟩ <;> ext x <;>
    simp only [mem_sdiff,mem_compl,mem_inter,mem_union] <;> grind

theorem Crossing.compl_right (h : Crossing S T) : Crossing S Tᶜ := by
  obtain ⟨a,b,c,d⟩ := compl_laws S T
  rw [Crossing,a,b,c,d]
  exact ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩

theorem Crossing.compl_left (h : Crossing S T) : Crossing Sᶜ T :=
  h.symm.compl_right.symm

theorem Crossing.union_ne_univ (h : Crossing S T) : S ∪ T ≠ univ := by
  obtain ⟨x,hx⟩ := h.2.2.2
  exact fun he => mem_compl.mp hx (he.symm ▸ mem_univ _)

section Parity

variable [DecidableEq E]

/-- Every odd weight contributes one modulo two. -/
theorem sum_parity (w : E → ℕ) (L : Finset E) :
    (∑ e ∈ L, w e) % 2 = (L ∩ candidates w).card % 2 := by
  have he : ∑ e ∈ L, w e = (L ∩ candidates w).card + 2 * ∑ e ∈ L, w e / 2 := by
    have hcard : (L ∩ candidates w).card = ∑ e ∈ L, if e ∈ candidates w then 1 else 0 := by
      rw [← sum_filter,filter_mem_eq_inter]
      simp
    rw [hcard,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [mem_candidates]
    split <;> omega
  omega

theorem cap_parity (G : E → Sym2 V) (w : E → ℕ) (S : Finset V) :
    cap G w S % 2 = (edgeCut G S ∩ candidates w).card % 2 :=
  sum_parity w _

omit [Fintype V] in
theorem between_parity (G : E → Sym2 V) (w : E → ℕ) (S T : Finset V) :
    between G w S T % 2 = (links G S T ∩ candidates w).card % 2 :=
  sum_parity w _

omit [Fintype E] in
theorem other_of_even {L : Finset E} (h : L.card % 2 = 0) (he : e ∈ L) :
    ∃ f ∈ L, f ≠ e := by
  by_contra hn
  have hs : L = {e} := by
    ext f
    rw [mem_singleton]
    exact ⟨fun hf => by_contra fun hne => hn ⟨f,hf,hne⟩,fun h => h.symm ▸ he⟩
  rw [hs,card_singleton] at h
  omega

theorem Tight.other_candidate (h : Tight G w k S) (hk : k % 2 = 0)
    (he : e ∈ edgeCut G S ∩ candidates w) : ∃ f ∈ edgeCut G S ∩ candidates w, f ≠ e := by
  refine other_of_even ?_ he
  rw [← cap_parity,h.2,hk]

end Parity


/-! ## Exact cut identities -/

private theorem sum_indicator [DecidableEq E] (w : E → ℕ) (L : Finset E) :
    ∑ e ∈ L, w e = ∑ e, if e ∈ L then w e else 0 := by
  classical
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

/-- Every label joining the two strict differences contributes the
extra two copies of its capacity in the submodularity identity. -/
theorem cap_inter_union (G : E → Sym2 V) (w : E → ℕ) (S T : Finset V) :
    cap G w S + cap G w T =
      cap G w (S ∩ T) + cap G w (S ∪ T) + 2 * between G w (S \ T) (T \ S) := by
  classical
  unfold cap between
  rw [sum_indicator w (edgeCut G S),sum_indicator w (edgeCut G T),
    sum_indicator w (edgeCut G (S ∩ T)),sum_indicator w (edgeCut G (S ∪ T)),
    sum_indicator w (links G (S \ T) (T \ S)),mul_sum,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨a,b,he⟩ : ∃ a b, G e = s(a,b) := by
    obtain ⟨a,b⟩ := G e
    exact ⟨a,b,rfl⟩
  simp only [mem_cut_of_eq he,mem_links_of_eq he,mem_sdiff,mem_inter,mem_union]
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    by_cases hc : a ∈ T <;> by_cases hd : b ∈ T <;> simp [ha,hb,hc,hd,two_mul]

theorem cap_submod (G : E → Sym2 V) (w : E → ℕ) (S T : Finset V) :
    cap G w (S ∩ T) + cap G w (S ∪ T) ≤ cap G w S + cap G w T := by
  rw [cap_inter_union G w S T]
  exact Nat.le_add_right ..

theorem cap_sdiff (G : E → Sym2 V) (w : E → ℕ) (S T : Finset V) :
    cap G w S + cap G w T =
      cap G w (S \ T) + cap G w (T \ S) + 2 * between G w (S ∩ T) (S ∪ T)ᶜ := by
  obtain ⟨a,b,c,d⟩ := compl_laws S T
  have he := cap_inter_union G w S Tᶜ
  rwa [cap_compl,a,b,c,← cap_compl G w (S ∪ Tᶜ),d] at he

theorem cap_split (G : E → Sym2 V) (w : E → ℕ) (hd : Disjoint S T) :
    cap G w S + cap G w T = cap G w (S ∪ T) + 2 * between G w S T := by
  rw [cap_inter_union G w S T,disjoint_iff_inter_eq_empty.mp hd,cap_empty,zero_add,
    sdiff_eq_self_of_disjoint hd,sdiff_eq_self_of_disjoint hd.symm]


/-! ## Tight shores -/

/-- Intersection and union preserve tightness whenever they are
nontrivial. The diagonal between the differences then has zero capacity. -/
theorem uncross (hsafe : Safe G w k) (hS : Tight G w k S) (hT : Tight G w k T)
    (hi : (S ∩ T).Nonempty) (hu : S ∪ T ≠ univ) :
    Tight G w k (S ∩ T) ∧ Tight G w k (S ∪ T) ∧ between G w (S \ T) (T \ S) = 0 := by
  have hn : IsNonTrivialCut (S ∩ T) :=
    ⟨hi,fun h => hS.1.2 (eq_univ_of_forall (fun v =>
      (mem_inter.mp (show v ∈ S ∩ T from h.symm ▸ mem_univ v)).1))⟩
  have hm : IsNonTrivialCut (S ∪ T) := ⟨hS.1.1.mono subset_union_left,hu⟩
  have he := cap_inter_union G w S T
  rw [hS.2,hT.2] at he
  have h₁ := hsafe _ hn
  have h₂ := hsafe _ hm
  exact ⟨⟨hn,by omega⟩,⟨hm,by omega⟩,by omega⟩

theorem Tight.inter (hS : Tight G w k S) (hT : Tight G w k T) (hsafe : Safe G w k)
    (hi : (S ∩ T).Nonempty) (hu : S ∪ T ≠ univ) : Tight G w k (S ∩ T) :=
  (uncross hsafe hS hT hi hu).1

theorem Tight.union (hS : Tight G w k S) (hT : Tight G w k T) (hsafe : Safe G w k)
    (hi : (S ∩ T).Nonempty) (hu : S ∪ T ≠ univ) : Tight G w k (S ∪ T) :=
  (uncross hsafe hS hT hi hu).2.1

omit [Fintype V] in
theorem links_mono (G : E → Sym2 V) {S' T' : Finset V} (hS : S ⊆ S') (hT : T ⊆ T') :
    links G S T ⊆ links G S' T' := by
  intro e he
  obtain ⟨x,hx,y,hy,he⟩ := (mem_links G).mp he
  exact (mem_links G).mpr ⟨x,hS hx,y,hT hy,he⟩

omit [Fintype V] in
theorem between_mono (G : E → Sym2 V) (w : E → ℕ) {S' T' : Finset V}
    (hS : S ⊆ S') (hT : T ⊆ T') : between G w S T ≤ between G w S' T' :=
  sum_le_sum_of_subset_of_nonneg (links_mono G hS hT) (fun _ _ _ => Nat.zero_le _)


theorem Crossing.tight_sdiff (h : Crossing S T) (hsafe : Safe G w k)
    (hS : Tight G w k S) (hT : Tight G w k T) : Tight G w k (S \ T) := by
  rw [← (compl_laws S T).2.1]
  exact hS.inter hT.compl hsafe h.compl_right.2.1 h.compl_right.union_ne_univ

theorem Crossing.tight_inter (h : Crossing S T) (hsafe : Safe G w k)
    (hS : Tight G w k S) (hT : Tight G w k T) : Tight G w k (S ∩ T) :=
  hS.inter hT hsafe h.2.1 h.union_ne_univ

theorem Crossing.tight_exterior (h : Crossing S T) (hsafe : Safe G w k)
    (hS : Tight G w k S) (hT : Tight G w k T) : Tight G w k (S ∪ T)ᶜ :=
  (hS.union hT hsafe h.2.1 h.union_ne_univ).compl

theorem Crossing.diagonals (h : Crossing S T) (hsafe : Safe G w k)
    (hS : Tight G w k S) (hT : Tight G w k T) :
    between G w (S \ T) (T \ S) = 0 ∧ between G w (S ∩ T) (S ∪ T)ᶜ = 0 := by
  refine ⟨(uncross hsafe hS hT h.2.1 h.union_ne_univ).2.2,?_⟩
  have he := cap_sdiff G w S T
  rw [hS.2,hT.2,(h.tight_sdiff hsafe hS hT).2,
    (h.symm.tight_sdiff hsafe hT hS).2] at he
  omega

omit [Fintype V] in
theorem weight_le_between (w : E → ℕ) (he : e ∈ links G S T) :
    w e ≤ between G w S T :=
  single_le_sum (f := w) (fun _ _ => Nat.zero_le _) he

/-- An edge cut by two crossing tight sets is on a zero-capacity diagonal. -/
theorem Crossing.weight_zero (h : Crossing S T) (hsafe : Safe G w k)
    (hS : Tight G w k S) (hT : Tight G w k T)
    (h₁ : e ∈ edgeCut G S) (h₂ : e ∈ edgeCut G T) : w e = 0 := by
  obtain ⟨a,ha,b,hb,he⟩ := mem_edgeCut.mp h₁
  have hb' := mem_compl.mp hb
  obtain ⟨hd,hc⟩ := h.diagonals hsafe hS hT
  rcases (mem_cut_of_eq he).mp h₂ with ⟨hat,hbt⟩ | ⟨hbt,hat⟩
  · have hm : e ∈ links G (S ∩ T) (S ∪ T)ᶜ := (mem_links G).mpr
      ⟨a,mem_inter.mpr ⟨ha,hat⟩,b,mem_compl.mpr (fun h => (mem_union.mp h).elim hb' hbt),he⟩
    exact Nat.eq_zero_of_le_zero ((weight_le_between w hm).trans hc.le)
  · have hm : e ∈ links G (S \ T) (T \ S) := (mem_links G).mpr
      ⟨a,mem_sdiff.mpr ⟨ha,hat⟩,b,mem_sdiff.mpr ⟨hbt,hb'⟩,he⟩
    exact Nat.eq_zero_of_le_zero ((weight_le_between w hm).trans hd.le)

theorem Crossing.not_both (h : Crossing S T) (hsafe : Safe G w k)
    (hS : Tight G w k S) (hT : Tight G w k T) (he : e ∈ candidates w)
    (h₁ : e ∈ edgeCut G S) (h₂ : e ∈ edgeCut G T) : False := by
  rw [mem_candidates,h.weight_zero hsafe hS hT h₁ h₂] at he
  contradiction

theorem cap_partition (G : E → Sym2 V) (w : E → ℕ) (S T : Finset V) :
    cap G w (S ∩ T) + cap G w (S \ T) =
      cap G w S + 2 * between G w (S ∩ T) (S \ T) := by
  have hd : Disjoint (S ∩ T) (S \ T) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_inter.mp h).2
  have hu : (S ∩ T) ∪ (S \ T) = S := by
    ext x
    simp only [mem_union,mem_inter,mem_sdiff]
    grind
  rw [cap_split G w hd,hu]

/-- Every proper nonempty part of a tight sector has at least half the
cut threshold in capacity to the rest of the sector. -/
theorem Tight.split_bound (hS : Tight G w k S) (hsafe : Safe G w k)
    (hi : (S ∩ T).Nonempty) (hd : (S \ T).Nonempty) :
    k ≤ 2 * between G w (S ∩ T) (S \ T) := by
  have sub {X : Finset V} (hne : X.Nonempty) (hx : X ⊆ S) : IsNonTrivialCut X :=
    ⟨hne,fun he => hS.1.2 (eq_univ_of_forall (fun v => hx (he.symm ▸ mem_univ v)))⟩
  have hi' := hsafe _ (sub hi inter_subset_left)
  have hd' := hsafe _ (sub hd sdiff_subset)
  have he := cap_partition G w S T
  rw [hS.2] at he
  omega


/-- Both parts of a tight sector are tight after a crossing, so the
partition identity gives equality in the half-capacity bound. -/
theorem Crossing.boundary (h : Crossing S T) (hsafe : Safe G w k)
    (hS : Tight G w k S) (hT : Tight G w k T) :
    2 * between G w (S ∩ T) (S \ T) = k := by
  have he := cap_partition G w S T
  rw [hS.2,(h.tight_inter hsafe hS hT).2,(h.tight_sdiff hsafe hS hT).2] at he
  omega

/-- All four boundaries have capacity k/2, in cyclic order. -/
theorem Crossing.sides (h : Crossing S T) (hsafe : Safe G w k)
    (hS : Tight G w k S) (hT : Tight G w k T) :
    between G w (S \ T) (S ∩ T) = k / 2 ∧
    between G w (S ∩ T) (T \ S) = k / 2 ∧
    between G w (T \ S) (S ∪ T)ᶜ = k / 2 ∧
    between G w (S ∪ T)ᶜ (S \ T) = k / 2 := by
  have h₁ := h.boundary hsafe hS hT
  have h₂ := h.symm.boundary hsafe hT hS
  have h₃ := h.compl_left.boundary hsafe hS.compl hT
  have h₄ := h.symm.compl_left.boundary hsafe hT.compl hS
  rw [between_comm] at h₁
  rw [inter_comm] at h₂
  rw [inter_comm,(compl_laws T S).2.1,(compl_laws T S).2.2.1,union_comm] at h₃
  rw [inter_comm,(compl_laws S T).2.1,(compl_laws S T).2.2.1,between_comm] at h₄
  omega

section Additivity

variable [DecidableEq E] {X Y Z : Finset V}

omit [Fintype V] in
theorem links_union (G : E → Sym2 V) (X Y Z : Finset V) :
    links G X (Y ∪ Z) = links G X Y ∪ links G X Z := by
  ext e
  rw [mem_union,mem_links,mem_links,mem_links]
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    exact (mem_union.mp hy).imp (fun h => ⟨x,hx,y,h,he⟩) (fun h => ⟨x,hx,y,h,he⟩)
  · rintro (⟨x,hx,y,hy,he⟩ | ⟨x,hx,y,hy,he⟩)
    · exact ⟨x,hx,y,mem_union_left _ hy,he⟩
    exact ⟨x,hx,y,mem_union_right _ hy,he⟩

omit [Fintype V] [DecidableEq E] in
theorem links_disjoint (G : E → Sym2 V) (hXY : Disjoint X Y) (hYZ : Disjoint Y Z) :
    Disjoint (links G X Y) (links G X Z) := by
  refine disjoint_left.mpr fun e he he' => ?_
  obtain ⟨x,_,y,hy,hxy⟩ := (mem_links G).mp he
  exact ((mem_links_of_eq hxy).mp he').elim
    (fun h => disjoint_left.mp hYZ hy h.2) (fun h => disjoint_left.mp hXY h.1 hy)

omit [Fintype V] [DecidableEq E] in
theorem between_union (G : E → Sym2 V) (w : E → ℕ) (hXY : Disjoint X Y)
    (hYZ : Disjoint Y Z) : between G w X (Y ∪ Z) = between G w X Y + between G w X Z := by
  classical
  unfold between
  rw [links_union,sum_union (links_disjoint G hXY hYZ)]

end Additivity

end MAP.EvenCuts
