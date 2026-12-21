/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Allowed
public import MAP.CloneHall
public import MAP.OddEar

/-!
# A factor-critical expansion of the local set in Section 5

The original vertices are the left summand. The right summand consists
of new representatives of one separator vertex. Assigning the surviving
separator vertices to the surviving components reduces both deletion
cases to matching the assigned pieces.
-/

@[expose] public section
namespace MAP.Twins

open Finset MAP.Separator MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} {t : ℕ} {b : V}

/-- Projection to the original graph when the new vertices copy b. -/
def project (b : V) (t : ℕ) : V ⊕ Fin t → V := Sum.elim id fun _ => b

/-- Add t true twins of b. Distinct representatives of b form a clique. -/
def graph (G : SimpleGraph V) (b : V) (t : ℕ) : SimpleGraph (V ⊕ Fin t) where
  Adj u v := u ≠ v ∧ (project b t u = project b t v ∨ G.Adj (project b t u) (project b t v))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm SimpleGraph.Adj.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance graphDecidable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : V) (t : ℕ) : DecidableRel (graph G b t).Adj := by
  intro u v
  unfold graph
  dsimp only
  infer_instance

/-- View the originals as vertices of the expansion. -/
abbrev orig (t : ℕ) : V ↪ V ⊕ Fin t := Function.Embedding.inl

/-- Expand X by including the t new representatives. Used for sets X
containing the copied vertex. -/
def expanded (X : Finset V) (t : ℕ) := X.disjSum (univ : Finset (Fin t))

variable {G : SimpleGraph V} {F X K : Finset V} {D H : Finset (Finset V)}

theorem orig_adj (G : SimpleGraph V) (b : V) (t : ℕ) (u v : V) :
    G.Adj u v ↔ (graph G b t).Adj (orig t u) (orig t v) := by
  change _ ↔ Sum.inl u ≠ (Sum.inl v : V ⊕ Fin t) ∧ (u = v ∨ G.Adj u v)
  constructor
  · intro h
    exact ⟨fun e => h.ne (Sum.inl.inj e), .inr h⟩
  · rintro ⟨hne, e | h⟩
    · exact (hne (congrArg Sum.inl e)).elim
    · exact h

theorem expanded_card (X : Finset V) (t : ℕ) : (expanded X t).card = X.card + t := by
  simp [expanded]

theorem orig_mem_expanded {x : V} : orig t x ∈ expanded X t ↔ x ∈ X :=
  inl_mem_disjSum

variable [DecidableEq V]

theorem expanded_image (hb : b ∈ X) :
    (expanded X t).image (project b t) = X := by
  ext x
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_image.mp h
    rcases mem_disjSum.mp hw with ⟨u,hu,rfl⟩ | ⟨i,_,rfl⟩
    · exact hu
    · exact hb
  · exact fun h => mem_image.mpr ⟨orig t x, orig_mem_expanded.mpr h, rfl⟩

theorem expanded_union (F X : Finset V) (t : ℕ) :
    expanded (F ∪ X) t = expanded F t ∪ X.map (orig t) := by
  ext w
  cases w with
  | inl v =>
    change orig t v ∈ expanded _ t ↔ orig t v ∈ _
    rw [orig_mem_expanded, mem_union, mem_union, orig_mem_expanded, mem_map']
  | inr i =>
    have h (S : Finset V) : Sum.inr i ∈ expanded S t := inr_mem_disjSum.mpr (mem_univ _)
    exact iff_of_true (h _) (mem_union_left _ (h _))

omit [DecidableEq V] in
theorem expanded_disjoint (hd : Disjoint F X) :
    Disjoint (expanded F t) (X.map (orig t)) := by
  refine disjoint_left.mpr ?_
  intro v hv h
  obtain ⟨x,hx,rfl⟩ := mem_map.mp h
  exact disjoint_left.mp hd (orig_mem_expanded.mp hv) hx

variable [Fintype V] [DecidableRel G.Adj]

/-- An induced set of original vertices remains factor-critical when
additional copies are created outside it. -/
theorem critical_map (hK : IsFactorCritical (G.induce (K : Set V))) :
    IsFactorCritical ((graph G b t).induce (↑(K.map (orig t)) : Set (V ⊕ Fin t))) := by
  obtain ⟨hn,hc⟩ := (factorCritical_induce_iff G K).mp hK
  refine (factorCritical_induce_iff _ _).mpr ⟨hn.map, ?_⟩
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
  rw [← map_erase]
  exact (exists_matching_map_iff (orig t) (orig_adj G b t) _).mp (hc _ hx)

/-- A bijective assignment in the projected incidence graph gives a
perfect matching on the union of the representatives and the designated
components in the expanded graph. -/
theorem match_assigned {S : Finset (V ⊕ Fin t)}
    (hp : (H : Set (Finset V)).PairwiseDisjoint id)
    (hfc : ∀ L ∈ H, IsFactorCritical (G.induce (L : Set V)))
    (hs : Disjoint S ((H.biUnion id).map (orig t)))
    (g : ↥S ≃ ↥H)
    (hg : ∀ a, project b t a.val ∈ neighborhood G (g a).val) :
    Matchable (graph G b t) (S ∪ (H.biUnion id).map (orig t)) := by
  let e : Finset V ↪ Finset (V ⊕ Fin t) := ⟨_, map_injective (orig t)⟩
  let R := H.map e
  have he : R.biUnion id = (H.biUnion id).map (orig t) := by
    ext z
    constructor
    · intro hz
      obtain ⟨L, hL, hzL⟩ := mem_biUnion.mp hz
      obtain ⟨K, hK, rfl⟩ := mem_map.mp hL
      obtain ⟨x, hx, rfl⟩ := mem_map.mp (show z ∈ K.map (orig t) from hzL)
      exact mem_map.mpr ⟨x, mem_biUnion.mpr ⟨K, hK, hx⟩, rfl⟩
    · intro hz
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
      obtain ⟨L, hL, hxL⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨e L, (mem_map' e).mpr hL, (mem_map' (orig t)).mpr hxL⟩
  have hp' : (R : Set (Finset (V ⊕ Fin t))).PairwiseDisjoint id := by
    intro K hK L hL hne
    obtain ⟨K, hk, rfl⟩ := mem_map.mp hK
    obtain ⟨L, hl, rfl⟩ := mem_map.mp hL
    exact (disjoint_map (orig t)).mpr (hp hk hl (fun h => hne (congrArg e h)))
  have hfc' (L : Finset (V ⊕ Fin t)) (hL : L ∈ R) :
      L.Nonempty ∧ ∀ v ∈ L, Matchable (graph G b t) (L.erase v) := by
    obtain ⟨K, hK, rfl⟩ := mem_map.mp hL
    exact (factorCritical_induce_iff _ _).mp (critical_map (hfc K hK))
  let f : ↥S → ↥R := fun a => ⟨e (g a).val, (mem_map' e).mpr (g a).property⟩
  have hf : Function.Injective f := by
    intro a a' h
    exact g.injective (Subtype.ext (e.injective (congrArg Subtype.val h)))
  have hex (a : ↥S) : ∃ v ∈ (f a).val, (graph G b t).Adj a.val v := by
    obtain ⟨_,v,hv,hadj⟩ := mem_neighborhood.mp (hg a)
    refine ⟨orig t v,(mem_map' (orig t)).mpr hv,?_,.inr hadj⟩
    exact fun h => hadj.ne (congrArg (project b t) h)
  choose x hx ha using hex
  have heq : S.card = R.card := by
    have hc := Fintype.card_congr g
    simpa only [R,card_map,Fintype.card_coe] using hc
  have hsr : Disjoint S (R.biUnion id) := by rwa [he]
  have hempty : Matchable (graph G b t) ∅ :=
    ⟨∅,⟨empty_subset _,fun _ h => (notMem_empty _ h).elim⟩,by simp [matchedFinset]⟩
  obtain ⟨M, hm, _, hv⟩ := assemble_perfect hp' (disjoint_empty_right _) hsr
    (disjoint_empty_left _) (fun L hL => (hfc' L hL).1) (fun L hL => (hfc' L hL).2)
    hempty heq f hf x hx ha
  rw [union_empty, he] at hv
  exact ⟨M, hm, hv⟩

/-- Restore two representatives joined by a clique edge. -/
private theorem restore_pair {U : Type*} [Fintype U] [DecidableEq U]
    {J : SimpleGraph U} [DecidableRel J.Adj] {S T : Finset U} {u v : U}
    (hu : u ∈ S) (hv : v ∈ S) (hadj : J.Adj u v) (hd : Disjoint S T)
    (h : Matchable J (((S.erase u).erase v) ∪ T)) : Matchable J (S ∪ T) := by
  have huv : Disjoint ({u,v} : Finset U) (((S.erase u).erase v) ∪ T) := by
    refine disjoint_union_right.mpr ⟨?_,hd.mono_left ?_⟩
    · simp [disjoint_insert_left]
    · exact insert_subset hu (singleton_subset_iff.mpr hv)
  have both := (matchable_pair hadj).union h huv
  rw [← union_assoc, insert_union, singleton_union, insert_erase
    (mem_erase.mpr ⟨hadj.ne.symm,hv⟩), insert_erase hu] at both
  exact both

/-- Deletion inside a component. Pair two twins, use the assignment
on the other components, and match the remainder of K internally. -/
theorem match_delete_component {S : Finset (V ⊕ Fin t)}
    (hp : (H : Set (Finset V)).PairwiseDisjoint id)
    (hfc : ∀ L ∈ H, IsFactorCritical (G.induce (L : Set V)))
    (hs : Disjoint S ((H.biUnion id).map (orig t)))
    {u v : V ⊕ Fin t} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (heq : project b t u = project b t v)
    (hK : K ∈ H) {w : V} (hw : w ∈ K)
    (g : ↥((S.erase u).erase v) ≃ ↥(H.erase K))
    (hg : ∀ a, project b t a.val ∈ neighborhood G (g a).val) :
    Matchable (graph G b t) ((S ∪ (H.biUnion id).map (orig t)).erase (orig t w)) := by
  let R := H.erase K
  have hsR : R.biUnion id ⊆ H.biUnion id := by
    intro x hx
    obtain ⟨L,hL,hxL⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨L,(mem_erase.mp hL).2,hxL⟩
  have hdR : Disjoint S ((R.biUnion id).map (orig t)) :=
    hs.mono_right (map_subset_map.mpr hsR)
  have hpR : (R : Set (Finset V)).PairwiseDisjoint id := by
    intro L hL M hM hne
    exact hp (mem_erase.mp hL).2 (mem_erase.mp hM).2 hne
  have hrest := match_assigned hpR (fun L hL => hfc L (mem_erase.mp hL).2)
    (hdR.mono_left ((erase_subset _ _).trans (erase_subset _ _))) g hg
  have hpair : (graph G b t).Adj u v := ⟨huv,.inl heq⟩
  have hwhole := restore_pair hu hv hpair hdR hrest
  have hdis : Disjoint (S ∪ (R.biUnion id).map (orig t)) (K.map (orig t)) := by
    refine disjoint_union_left.mpr ⟨hs.mono_right (map_subset_map.mpr ?_), ?_⟩
    · exact fun _ hx => mem_biUnion.mpr ⟨K,hK,hx⟩
    · apply (disjoint_map _).mpr
      rw [disjoint_left]
      intro x hx hKx
      obtain ⟨L, hL, hxL⟩ := mem_biUnion.mp hx
      exact disjoint_left.mp (hp (mem_erase.mp hL).2 hK (mem_erase.mp hL).1) hxL hKx
  have hcomp : Matchable (graph G b t) ((K.map (orig t)).erase (orig t w)) :=
    ((factorCritical_induce_iff _ _).mp (critical_map (hfc K hK))).2 _
      ((mem_map' (orig t)).mpr hw)
  have he : H.biUnion id = R.biUnion id ∪ K := by
    calc
      H.biUnion id = (insert K R).biUnion id := by rw [show insert K R = H from insert_erase hK]
      _ = _ := by rw [biUnion_insert, id_eq, union_comm]
  rw [he, map_union, ← union_assoc, erase_union_distrib,
    erase_eq_of_notMem (disjoint_right.mp hdis ((mem_map' (orig t)).mpr hw))]
  exact hwhole.union hcomp (hdis.mono_right (erase_subset _ _))

/-- The factor-critical expansion of the local set X in Section 5.
Adding |H| + 1 - |F| copies of b suffices. -/
theorem local_factorCritical (hmin : Minimal D (neighborhood G) F)
    (hH : H = confined D (neighborhood G) F)
    (hp : (H : Set (Finset V)).PairwiseDisjoint id)
    (hd : Disjoint F (H.biUnion id))
    (hfc : ∀ L ∈ H, IsFactorCritical (G.induce (L : Set V)))
    (hne : ∀ L ∈ H, (neighborhood G L).Nonempty)
    (hb : b ∈ F) (ht : t = H.card + 1 - F.card) :
    IsFactorCritical ((graph G b t).induce
      (↑(expanded (F ∪ H.biUnion id) t) : Set (V ⊕ Fin t))) := by
  subst H
  let R := confined D (neighborhood G) F
  let S := expanded F t
  have hs : Disjoint S ((R.biUnion id).map (orig t)) := expanded_disjoint hd
  have hproj : S.image (project b t) = F := expanded_image hb
  have hcard : S.card = R.card + 1 := by
    have hle : F.card ≤ R.card := hmin.large
    change t = R.card + 1 - F.card at ht
    rw [expanded_card]
    omega
  rw [expanded_union]
  refine (factorCritical_induce_iff _ _).mpr
    ⟨⟨orig t b, mem_union_left _ (orig_mem_expanded.mpr hb)⟩, ?_⟩
  intro z hz
  change Matchable (graph G b t) ((S ∪ (R.biUnion id).map (orig t)).erase z)
  rcases mem_union.mp hz with h | h
  · obtain ⟨g,hg⟩ := hmin.assign_delete_one hne hproj hcard h
    rw [erase_union_distrib,erase_eq_of_notMem (disjoint_left.mp hs h)]
    exact match_assigned hp hfc (hs.mono_left (erase_subset _ _)) g hg
  · obtain ⟨w, hw, rfl⟩ := mem_map.mp h
    obtain ⟨K, hK, hwK⟩ := mem_biUnion.mp hw
    obtain ⟨u,hu,v,hv,huv,heq⟩ := hmin.twins_exist hproj hcard
    obtain ⟨g,hg⟩ := hmin.assign_delete_twins hne hproj hcard hK hu hv huv heq
    exact match_delete_component hp hfc hs hu hv huv heq hK hwK g hg

/-- Apply the local expansion directly to the barrier constructed
in Lemma 3.1. -/
theorem barrier_factorCritical {i : V} {A C : Finset V}
    (h : Barrier G i A C D) (hconn : G.Connected)
    (hFA : F ⊆ A) (hmin : Minimal D (neighborhood G) F)
    (hH : H = confined D (neighborhood G) F)
    (hb : b ∈ F) (ht : t = H.card + 1 - F.card) :
    IsFactorCritical ((graph G b t).induce
      (↑(expanded (F ∪ H.biUnion id) t) : Set (V ⊕ Fin t))) := by
  have hsub : H ⊆ D := by rw [hH]; exact filter_subset _ _
  refine local_factorCritical hmin hH (fun _ hk _ hl hn => h.pairwise (hsub hk) (hsub hl) hn)
    (h.ad.mono hFA ?_) ?_ (fun _ hL => h.neighbors_nonempty hconn (hsub hL)) hb ht
  · intro x hx
    obtain ⟨L,hL,hxL⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨L,hsub hL,hxL⟩
  · intro K hK
    obtain ⟨m,hm⟩ := h.odd _ (hsub hK)
    exact (factorCritical_induce_iff _ _).mpr ⟨card_pos.mp (by omega),h.critical _ (hsub hK)⟩

end MAP.Twins
