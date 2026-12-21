/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Contraction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Paying for copies in the true-twin expansion

For a component D, the sum of its singleton cuts plus its boundary counts
each label touching D twice. Different components with all exits in the
separator touch disjoint label sets. Their total mass therefore gives a
lower bound on the mass lost by contracting the separator and these
components together.
-/

@[expose] public section

namespace MAP.Mass
open Finset Cslib.Multigraph Cslib.WeightedCut MAP.Contraction

variable {V E : Type} [DecidableEq V] [Fintype E] (ends : E → Sym2 V)

/-- Labels with at least one endpoint in D. -/
def touching (D : Finset V) : Finset E :=
  univ.filter (fun e => ∃ v ∈ D, v ∈ ends e)

/-- Labels with both endpoints in X. -/
def internal (X : Finset V) : Finset E :=
  univ.filter (fun e => (ends e).toFinset ⊆ X)

@[simp] theorem mem_touching {D : Finset V} {e : E} :
    e ∈ touching ends D ↔ ∃ v ∈ D, v ∈ ends e := by
  simp only [touching, mem_filter, mem_univ, true_and]

@[simp] theorem mem_internal {X : Finset V} {e : E} :
    e ∈ internal ends X ↔ ∀ v ∈ ends e, v ∈ X := by
  simp only [internal, mem_filter, mem_univ, true_and, subset_iff, Sym2.mem_toFinset]

variable [Fintype V] (w : E → ℝ)

private theorem cut_pair (S : Finset V) {e : E} {a b : V} (hab : ends e = s(a,b)) :
    e ∈ edgeCut ends S ↔ (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) := by
  simp only [mem_edgeCut, hab, Sym2.eq_iff, mem_compl]
  constructor
  · rintro ⟨v,hv,u,hu,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact Or.inl ⟨hv,hu⟩
    · exact Or.inr ⟨hv,hu⟩
  · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
    · exact ⟨a,ha,b,hb,Or.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b,hb,a,ha,Or.inr ⟨rfl,rfl⟩⟩

private theorem count_one [DecidableEq E] (D : Finset V) (e : E) (hn : ¬ (ends e).IsDiag) :
    (∑ v ∈ D, if e ∈ edgeCut ends {v} then w e else 0) +
      (if e ∈ edgeCut ends D then w e else 0) =
      2 * (if e ∈ touching ends D then w e else 0) := by
  obtain ⟨a,b,hab⟩ : ∃ a b, ends e = s(a,b) := by
    obtain ⟨a,b⟩ := ends e
    exact ⟨a,b,rfl⟩
  have hn' : a ≠ b := by simpa [hab, Sym2.mk_isDiag_iff] using hn
  have he (v : V) : (if e ∈ edgeCut ends {v} then w e else 0) =
      (if v = a then w e else 0) + (if v = b then w e else 0) := by
    by_cases ha : v = a
    · subst v
      simp [cut_pair ends _ hab, hn', hn'.symm]
    by_cases hb : v = b
    · subst v
      simp [cut_pair ends _ hab, hn', hn'.symm]
    simp [cut_pair ends _ hab, ha, hb, Ne.symm ha, Ne.symm hb]
  have ht : e ∈ touching ends D ↔ a ∈ D ∨ b ∈ D := by
    simp only [mem_touching, hab, Sym2.mem_iff]
    constructor
    · rintro ⟨v,hv,rfl | rfl⟩
      · exact .inl hv
      · exact .inr hv
    · rintro (ha | hb)
      · exact ⟨a,ha,.inl rfl⟩
      · exact ⟨b,hb,.inr rfl⟩
  simp_rw [he, sum_add_distrib, sum_ite_eq']
  by_cases ha : a ∈ D <;> by_cases hb : b ∈ D <;>
    simp [cut_pair ends _ hab, ht, ha, hb, two_mul]

/-- Degree sum with the boundary term, counting all labels separately. -/
theorem sum_singletons_add_cut (hloop : ∀ e, ¬ (ends e).IsDiag) (D : Finset V) :
    (∑ v ∈ D, ∑ e ∈ edgeCut ends {v}, w e) + (∑ e ∈ edgeCut ends D, w e) =
      2 * ∑ e ∈ touching ends D, w e := by
  classical
  have he (S : Finset E) : (∑ e ∈ S, w e) = ∑ e, if e ∈ S then w e else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [he]
  rw [sum_comm, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun e _ => count_one ends w D e (hloop e)

/-- Each component contributes its order plus one, even if its cut is tight. -/
theorem touching_lower (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hcut : ∀ S, IsNonTrivialCut S → 2 ≤ ∑ e ∈ edgeCut ends S, w e)
    {D : Finset V} (hD : IsNonTrivialCut D) :
    (D.card : ℝ) + 1 ≤ ∑ e ∈ touching ends D, w e := by
  have hc := (isNonTrivialCut_iff_card _).mp hD
  have n : 2 ≤ Fintype.card V := by omega
  have hd : (∑ _v ∈ D, (2 : ℝ)) ≤ ∑ v ∈ D, ∑ e ∈ edgeCut ends {v}, w e :=
    sum_le_sum fun v _ => hcut _ (isNonTrivialCut_singleton n v)
  rw [sum_const, nsmul_eq_mul] at hd
  linarith [sum_singletons_add_cut ends w hloop D, hcut D hD]

variable {F D : Finset V} {H : Finset (Finset V)}

omit [Fintype V] in
/-- Every label touching D stays within F ∪ D. -/
theorem touching_subset_internal
    (hexit : ∀ v ∈ D, ∀ u, (toSimpleGraph ends).Adj v u → u ∉ D → u ∈ F) :
    touching ends D ⊆ internal ends (F ∪ D) := by
  intro e he
  obtain ⟨v,hv,hve⟩ := (mem_touching ends).mp he
  obtain ⟨u,hu⟩ := Sym2.mem_iff_exists.mp hve
  rw [mem_internal, hu]
  intro a ha
  rcases Sym2.mem_iff.mp ha with rfl | rfl
  · exact mem_union_right _ hv
  · by_cases h : a ∈ D
    · exact mem_union_right _ h
    · have hne : v ≠ a := by rintro rfl; contradiction
      exact mem_union_left _ (hexit v hv a (toSimpleGraph_adj.mpr ⟨hne,e,hu⟩) h)

omit [Fintype V] in
/-- The exit condition excludes edges between distinct components. -/
theorem touching_pairwise
    (hpair : (H : Set (Finset V)).PairwiseDisjoint id)
    (hdisj : ∀ K ∈ H, Disjoint F K)
    (hexit : ∀ K ∈ H, ∀ v ∈ K, ∀ u, (toSimpleGraph ends).Adj v u → u ∉ K → u ∈ F) :
    (H : Set (Finset V)).PairwiseDisjoint (touching ends) := by
  intro K hK L hL hne
  apply disjoint_left.mpr
  intro e h1 h2
  obtain ⟨v,hv,hve⟩ := (mem_touching ends).mp h2
  have h := (mem_internal ends).mp (touching_subset_internal ends (hexit K hK) h1) v hve
  rcases mem_union.mp h with hf | hk
  · exact disjoint_left.mp (hdisj L hL) hf hv
  · exact disjoint_left.mp (hpair hK hL hne) hk hv

/-- The internal weight bound of Section 5. The surplus is expressed
as a natural number to coincide with the number of copies needed. -/
theorem internal_lower (hloop : ∀ e, ¬ (ends e).IsDiag)
    (hw : ∀ e, 0 ≤ w e)
    (hcut : ∀ S, IsNonTrivialCut S → 2 ≤ ∑ e ∈ edgeCut ends S, w e)
    (hF : F.Nonempty) (hsize : F.card ≤ H.card)
    (hpair : (H : Set (Finset V)).PairwiseDisjoint id)
    (hdisj : ∀ K ∈ H, Disjoint F K) (hne : ∀ K ∈ H, K.Nonempty)
    (hexit : ∀ K ∈ H, ∀ v ∈ K, ∀ u, (toSimpleGraph ends).Adj v u → u ∉ K → u ∈ F) :
    ((F ∪ H.biUnion id).card : ℝ) + ↑(H.card - F.card) ≤
      ∑ e ∈ internal ends (F ∪ H.biUnion id), w e := by
  classical
  have hsub : H.biUnion (touching ends) ⊆ internal ends (F ∪ H.biUnion id) := by
    intro e he
    obtain ⟨K,hK,heK⟩ := mem_biUnion.mp he
    rw [mem_internal]
    intro v hv
    have hu := (mem_internal ends).mp (touching_subset_internal ends (hexit K hK) heK) v hv
    exact mem_union.mpr ((mem_union.mp hu).imp_right fun h => mem_biUnion.mpr ⟨K,hK,h⟩)
  have hc : ∀ K ∈ H, IsNonTrivialCut K := by
    intro K hK
    obtain ⟨v,hv⟩ := hF
    exact ⟨hne K hK, fun h => disjoint_left.mp (hdisj K hK) hv (h.symm ▸ mem_univ v)⟩
  have hd : Disjoint F (H.biUnion id) := (disjoint_biUnion_right ..).mpr hdisj
  calc
    _ = ∑ K ∈ H, ((K.card : ℝ) + 1) := by
      rw [card_union_of_disjoint hd, card_biUnion hpair, Nat.cast_add, Nat.cast_sub hsize,
        Nat.cast_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      simp only [id_eq]
      linarith
    _ ≤ ∑ K ∈ H, ∑ e ∈ touching ends K, w e :=
      sum_le_sum fun K hK => touching_lower ends w hloop hcut (hc K hK)
    _ = ∑ e ∈ H.biUnion (touching ends), w e :=
      (sum_biUnion (touching_pairwise ends hpair hdisj hexit)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun e _ _ => hw e

/-- Specialization to the simple edge labels used in
§4.1 and in the block graph weight theorem. -/
theorem internal_lower_simple (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : G.edgeSet → ℝ) (hx : ∀ e, 0 ≤ x e)
    (hcut : ∀ S, IsNonTrivialCut S →
      2 ≤ ∑ e ∈ edgeCut (fun e : G.edgeSet => e.val) S, x e)
    (hF : F.Nonempty) (hsize : F.card ≤ H.card)
    (hpair : (H : Set (Finset V)).PairwiseDisjoint id)
    (hdisj : ∀ K ∈ H, Disjoint F K) (hne : ∀ K ∈ H, K.Nonempty)
    (hexit : ∀ K ∈ H, ∀ v ∈ K, ∀ u, G.Adj v u → u ∉ K → u ∈ F) :
    ((F ∪ H.biUnion id).card : ℝ) + ↑(H.card - F.card) ≤
      ∑ e ∈ internal (fun e : G.edgeSet => e.val) (F ∪ H.biUnion id), x e := by
  refine internal_lower (fun e : G.edgeSet => e.val) x
    (fun e => G.not_isDiag_of_mem_edgeSet e.property) hx hcut hF hsize hpair hdisj hne ?_
  intro K hK v hv u huv
  obtain ⟨_,e,he⟩ := toSimpleGraph_adj.mp huv
  exact hexit K hK v hv u (G.mem_edgeSet.mp (he ▸ e.property))

/-- After contracting X, none names the contracted vertex. -/
abbrev Quotient (X : Finset V) := Option {v : V // v ∉ X}

def collapse (X : Finset V) (v : V) : Quotient X :=
  if h : v ∈ X then none else some ⟨v,h⟩

omit [Fintype V] in
theorem collapse_surjective {X : Finset V} (hne : X.Nonempty) :
    Function.Surjective (collapse X) := by
  rintro (_ | ⟨v,hv⟩)
  · obtain ⟨v,hv⟩ := hne
    exact ⟨v, by simp [collapse,hv]⟩
  · exact ⟨v, by simp [collapse,hv]⟩

theorem card_quotient (X : Finset V) :
    Fintype.card (Quotient X) + X.card = Fintype.card V + 1 := by
  unfold Quotient
  rw [Fintype.card_option, Fintype.card_subtype_compl (fun v => v ∈ X), Fintype.card_coe]
  have h := X.card_le_univ
  omega

omit [Fintype V] in
theorem mem_internal_iff_diag (X : Finset V) {e : E} (hn : ¬ (ends e).IsDiag) :
    e ∈ internal ends X ↔ ((ends e).map (collapse X)).IsDiag := by
  obtain ⟨a,b,hab⟩ : ∃ a b, ends e = s(a,b) := by
    obtain ⟨a,b⟩ := ends e
    exact ⟨a,b,rfl⟩
  have hn' : a ≠ b := by simpa [hab, Sym2.mk_isDiag_iff] using hn
  rw [mem_internal, hab, Sym2.map_mk, Sym2.mk_isDiag_iff]
  have he : (∀ v ∈ s(a,b), v ∈ X) ↔ a ∈ X ∧ b ∈ X := by
    simp [Sym2.mem_iff, or_imp, forall_and]
  rw [he]
  by_cases ha : a ∈ X <;> by_cases hb : b ∈ X <;> simp [collapse, ha, hb, hn']

omit [Fintype V] in
theorem sum_collapse_add_internal (hloop : ∀ e, ¬ (ends e).IsDiag) (X : Finset V) :
    (∑ e : Live ends (collapse X), w e.val) + (∑ e ∈ internal ends X, w e) = ∑ e, w e := by
  rw [sum_subtype _ (fun e => mem_internal_iff_diag ends X (hloop e))]
  exact sum_project_add_internal ends (collapse X) w

/-- The order and budget inequalities used by the recursive call. -/
theorem collapse_budget (hloop : ∀ e, ¬ (ends e).IsDiag) {X : Finset V} {p : ℕ}
    (hmass : (X.card : ℝ) + p ≤ ∑ e ∈ internal ends X, w e) :
    (∑ e : Live ends (collapse X), w e.val) - Fintype.card (Quotient X) + (p + 1 : ℝ) ≤
      (∑ e, w e) - Fintype.card V := by
  have hn : (Fintype.card (Quotient X) : ℝ) + X.card = (Fintype.card V : ℝ) + 1 := by
    exact_mod_cast card_quotient X
  linarith [sum_collapse_add_internal ends w hloop X]

/-- Every cut of a nonempty contraction keeps its full mass. -/
theorem collapse_cut_bound (hcut : ∀ S, IsNonTrivialCut S → 2 ≤ ∑ e ∈ edgeCut ends S, w e)
    {X : Finset V} (hne : X.Nonempty) {S : Finset (Quotient X)} (hS : IsNonTrivialCut S) :
    2 ≤ ∑ e ∈ edgeCut (project ends (collapse X)) S, w e.val := by
  rw [sum_edgeCut]
  exact hcut _ (nontrivial_lift _ (collapse_surjective hne) hS)

/-- The order pays for at least as many copies as the recursion requires. -/
theorem order_budget (hF : F.Nonempty) (hsize : F.card ≤ H.card)
    (hpair : (H : Set (Finset V)).PairwiseDisjoint id)
    (hdisj : ∀ K ∈ H, Disjoint F K) (hne : ∀ K ∈ H, K.Nonempty) :
    Fintype.card (Quotient (F ∪ H.biUnion id)) + (H.card - F.card + 1) ≤ Fintype.card V := by
  have hd : Disjoint F (H.biUnion id) := (disjoint_biUnion_right ..).mpr hdisj
  have hlo : H.card ≤ (H.biUnion id).card := by
    rw [card_biUnion hpair]
    simpa using (sum_le_sum
      (show ∀ K ∈ H, 1 ≤ (id K : Finset V).card from fun K hK => card_pos.mpr (hne K hK)))
  have hp := card_pos.mpr hF
  have hn := card_quotient (F ∪ H.biUnion id)
  rw [card_union_of_disjoint hd] at hn
  omega

variable (G : SimpleGraph V) (X : Finset V)

/-- The simple quotient forgets multiplicities only after dropping loops. -/
def contractGraph : SimpleGraph (Quotient X) :=
  toSimpleGraph (project (fun e : G.edgeSet => e.val) (collapse X))

instance contractGraphDecidable [DecidableRel G.Adj] :
    DecidableRel (contractGraph G X).Adj := fun _ _ =>
  decidable_of_iff _ (toSimpleGraph_adj.symm)

/-- Each surviving label determines an edge of the quotient. -/
def contractionEdge (e : Live (fun a : G.edgeSet => a.val) (collapse X)) :
    (contractGraph G X).edgeSet :=
  ⟨project (fun a : G.edgeSet => a.val) (collapse X) e, by
    rw [contractGraph, edgeSet_toSimpleGraph]
    exact ⟨⟨e, rfl⟩, e.property⟩⟩

/-- Admissible weights for the simple quotient, given the mass budget.
Parallel projected edges contribute through the sum of their weights. -/
theorem contractGraph_weights [DecidableRel G.Adj] (x : G.edgeSet → ℝ)
    (hx : ∀ e, 0 ≤ x e)
    (hcut : ∀ S, IsNonTrivialCut S →
      2 ≤ ∑ e ∈ edgeCut (fun e : G.edgeSet => e.val) S, x e)
    (hne : X.Nonempty) {p : ℕ}
    (hmass : (X.card : ℝ) + p ≤ ∑ e ∈ internal (fun e : G.edgeSet => e.val) X, x e) :
    ∃ y : (contractGraph G X).edgeSet → ℝ, (∀ a, 0 ≤ y a) ∧
      (∑ a, y a) - Fintype.card (Quotient X) + (p + 1 : ℝ) ≤
          (∑ e, x e) - Fintype.card V ∧
      ∀ S : Finset (Quotient X), IsNonTrivialCut S →
        2 ≤ ∑ a ∈ edgeCut (fun a : (contractGraph G X).edgeSet => a.val) S, y a := by
  let z : Live (fun e : G.edgeSet => e.val) (collapse X) → ℝ := fun e => x e.val
  refine ⟨aggregate (contractionEdge G X) z, aggregate_nonneg _ (fun i => hx i.val), ?_, ?_⟩
  · rw [sum_aggregate]
    exact collapse_budget (fun e : G.edgeSet => e.val) x
      (fun e => G.not_isDiag_of_mem_edgeSet e.property) hmass
  · intro S hS
    rw [sum_edgeCut_aggregate]
    exact collapse_cut_bound (fun e : G.edgeSet => e.val) x hcut hne hS

/-- The factor-critical base case needs no copies. -/
theorem order_le_weight (hloop : ∀ e, ¬ (ends e).IsDiag) (hn : 2 ≤ Fintype.card V)
    (hcut : ∀ S, IsNonTrivialCut S → 2 ≤ ∑ e ∈ edgeCut ends S, w e) :
    (Fintype.card V : ℝ) ≤ ∑ e, w e := by
  have hd : (∑ _v : V, (2 : ℝ)) ≤ ∑ v : V, ∑ e ∈ edgeCut ends {v}, w e :=
    sum_le_sum fun v _ => hcut _ (isNonTrivialCut_singleton hn v)
  rw [sum_const, nsmul_eq_mul, card_univ, Network.sum_singletons ends hloop w] at hd
  linarith

/-- If X fills the graph, its mass pays for all p + 1 copies directly. -/
theorem full_budget (hw : ∀ e, 0 ≤ w e) (hX : X = univ) {p : ℕ}
    (hmass : (X.card : ℝ) + p ≤ ∑ e ∈ internal ends X, w e) :
    (p : ℝ) + 1 ≤ (∑ e, w e) - Fintype.card V + 1 := by
  have hu := hmass.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => hw e)
  rw [hX,card_univ] at hu
  linarith

theorem two_le_card_quotient (hX : X ≠ univ) : 2 ≤ Fintype.card (Quotient X) := by
  have h := card_lt_iff_ne_univ X |>.mpr hX
  have hn := card_quotient X
  omega

end MAP.Mass
