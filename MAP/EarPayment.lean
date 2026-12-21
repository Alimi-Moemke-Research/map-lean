/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Contacts
public import MAP.Assembly

/-!
# Paying for ears in the fixed representative graph

The saving of Lemma 4.4 is local to one component of the inactive graph.
Extend a witnessing maximum matching across its complement, then apply
the payment inequality with all inactive representatives. The initial
bound uses only factor-criticality and the existence of an active root.
-/

@[expose] public section
namespace MAP.Matching

open Finset SimpleGraph
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {C S U : Finset V} {M N : Finset (Sym2 V)}

omit [DecidableRel G.Adj] in
/-- Removing the matching edges touching U leaves only vertices outside U. -/
theorem covered_remainder (h : matchedFinset M ⊆ S) (U : Finset V) :
    matchedFinset (M \ lost M U) ⊆ S \ U := by
  intro v hv
  obtain ⟨hu,e,he,hve⟩ := mem_filter.mp hv
  obtain ⟨hem,hnot⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨h (mem_filter.mpr ⟨hu,e,hem,hve⟩),
    fun hv' => hnot (mem_filter.mpr ⟨hem,v,hv',hve⟩)⟩

/-- If C has no edges to the rest of S, a matching supported on S
uses only internal edges of C at the vertices of C. -/
theorem covered_local (sep : ∀ x ∈ C, ∀ y ∈ S \ C, ¬ G.Adj x y)
    (hm : IsEdgeMatching G M) (hs : matchedFinset M ⊆ S) :
    matchedFinset (lost M C) ⊆ C := by
  intro v hv
  obtain ⟨hu,e,he,hve⟩ := mem_filter.mp hv
  obtain ⟨hem,x,hx,hxe⟩ := mem_filter.mp he
  have hvS := hs (mem_filter.mpr ⟨hu,e,hem,hve⟩)
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp hxe
  rcases Sym2.mem_iff.mp hve with rfl | rfl
  · exact hx
  · by_contra hvC
    exact sep x hx v (mem_sdiff.mpr ⟨hvS,hvC⟩) (G.mem_edgeFinset.mp (hm.1 hem))

/-- The union of maximum matchings on the two sides of an empty cut
is maximum on the entire domain. -/
theorem MaxOn.union_component (hm : MaxOn G C M) (hn : MaxOn G (S \ C) N)
    (hC : C ⊆ S) (sep : ∀ x ∈ C, ∀ y ∈ S \ C, ¬ G.Adj x y) :
    MaxOn G S (M ∪ N) := by
  have hd : Disjoint (matchedFinset M) (matchedFinset N) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hn.2.1 hy)).2 (hm.2.1 hx)
  have hu := matching_union hm.1 hn.1 hd
  refine ⟨hu, ?_, ?_⟩
  · rw [covered_union]
    exact union_subset (hm.2.1.trans hC) (hn.2.1.trans sdiff_subset)
  · intro P hp hps
    have hleft := hm.2.2 (lost P C) (edgeMatching_subset hp (filter_subset _ _))
      (covered_local sep hp hps)
    have hright := hn.2.2 (P \ lost P C) (edgeMatching_subset hp sdiff_subset)
      (covered_remainder hps C)
    have hsum : (P \ lost P C).card + (lost P C).card = P.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have htotal := matchedFinset_card_eq_two_mul hu
    rw [covered_union,card_union_of_disjoint hd,matchedFinset_card_eq_two_mul hm.1,
      matchedFinset_card_eq_two_mul hn.1] at htotal
    omega


/-- Any saving witnessed on one component is also witnessed by a maximum
matching of the inactive graph. The set U consists of ambient vertices. -/
theorem extend_saving (hC : C ⊆ S) (sep : ∀ x ∈ C, ∀ y ∈ S \ C, ¬ G.Adj x y)
    {T : Finset (C : Set V)} (save : Saves (G.induce (C : Set V)) T)
    (hU : T.map (incl C) = U) :
    ∃ M, MaxOn G S M ∧
      ((∃ x ∈ U, x ∉ matchedFinset M) ∨ (∃ x ∈ U, ∃ y ∈ U, s(x,y) ∈ M)) := by
  obtain ⟨L,hl,hs⟩ := save
  obtain ⟨R,hr,_⟩ := exists_maxOn_of_induce G (S \ C)
  have he := (maxOn_induce_iff.mpr hl).union_component hr hC sep
  subst U
  refine ⟨_,he,?_⟩
  rcases hs with ⟨x,hx,hmiss⟩ | ⟨x,hx,y,hy,hxy⟩
  · refine .inl ⟨incl C x,(mem_map' _).mpr hx,?_⟩
    rw [covered_union,matched_map]
    intro hv
    rcases mem_union.mp hv with hf | hr'
    · exact hmiss ((mem_map' _).mp hf)
    · exact (mem_sdiff.mp (hr.2.1 hr')).2 x.property
  · refine .inr ⟨incl C x,(mem_map' _).mpr hx,incl C y,(mem_map' _).mpr hy,?_⟩
    exact mem_union_left _ ((mem_map' _).mpr hxy)

/-- An arbitrary maximum matching may be used for computing the potential.
Only the proof uses the matching from the saving witness. -/
theorem pay_ear_of_saves (hC : C ⊆ S) (sep : ∀ x ∈ C, ∀ y ∈ S \ C, ¬ G.Adj x y)
    {T : Finset (C : Set V)} (save : Saves (G.induce (C : Set V)) T)
    (hU : T.map (incl C) = U) (hm : MaxOn G S M) (hn : MaxOn G (S \ U) N)
    {n t : ℕ} (ht : t ≤ n) :
    (n - t + (S \ U).card - N.card) + (t + 1) ≤ n + S.card - M.card := by
  obtain ⟨L,hl,hpaid⟩ := extend_saving hC sep save hU
  have hus : U ⊆ S := by
    rw [← hU]
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_map.mp hx
    exact hC y.property
  rw [hm.card_induce, ← hl.card_induce]
  exact pay_ear hus hl hn hpaid ht

/-- Potential in the fixed ambient representative graph. -/
def potential (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (n : ℕ) : ℕ :=
  n + S.card - maxMatchingSize (G.induce (S : Set V))

theorem potential_drop (hC : C ⊆ S) (sep : ∀ x ∈ C, ∀ y ∈ S \ C, ¬ G.Adj x y)
    {T : Finset (C : Set V)} (save : Saves (G.induce (C : Set V)) T)
    (hU : T.map (incl C) = U) {n t : ℕ} (ht : t ≤ n) :
    potential G (S \ U) (n - t) + (t + 1) ≤ potential G S n := by
  obtain ⟨M,hm,hM⟩ := exists_maxOn_of_induce G S
  obtain ⟨N,hn,hN⟩ := exists_maxOn_of_induce G (S \ U)
  unfold potential
  rw [← hM,← hN]
  exact pay_ear_of_saves hC sep save hU hm hn ht


/-- Delete one root representative from a factor-critical graph and
remove the matching edges affected by all other root representatives.
There is no loss for the root vertex already absent from the matching. -/
theorem initial_bound_of_factorCritical (fc : IsFactorCritical G) (hS : S ≠ univ)
    (hm : MaxOn G S M) {m z : ℕ} (htotal : Fintype.card V = m + z) (hpos : 1 ≤ m) :
    2 * (m - 1 + S.card - M.card) + 3 ≤ 3 * m + z := by
  obtain ⟨r,hr⟩ : ∃ r : V, r ∉ S := by
    by_contra! hn
    exact hS (eq_univ_of_forall hn)
  obtain ⟨P,hp,hmatch⟩ := ((factorCritical_iff G).mp fc).2 r
  let W := (univ \ S).erase r
  have hw : W.card + 1 = (univ \ S).card :=
    card_erase_add_one (mem_sdiff.mpr ⟨mem_univ _,hr⟩)
  have hc := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at hc
  have hperfect : 2 * P.card + 1 = m + z := by
    rw [← matchedFinset_card_eq_two_mul hp,hmatch,card_erase_add_one (mem_univ _),
      card_univ,htotal]
  apply MAP.initial_bound (k := W.card) (by omega) hperfect _ hpos
  have hkeep : matchedFinset (P \ lost P W) ⊆ S := by
    intro x hx
    obtain ⟨hu,hw'⟩ := mem_sdiff.mp (covered_remainder hmatch.subset W hx)
    by_contra hn
    exact hw' (mem_erase.mpr ⟨(mem_erase.mp hu).1,mem_sdiff.mpr ⟨mem_univ _,hn⟩⟩)
  have h := hm.2.2 _ (edgeMatching_subset hp sdiff_subset) hkeep
  have hcount : (P \ lost P W).card + (lost P W).card = P.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hlose := lost_le hp W
  omega

theorem initial_potential (fc : IsFactorCritical G) (hS : S ≠ univ)
    {m z : ℕ} (htotal : Fintype.card V = m + z) (hpos : 1 ≤ m) :
    2 * potential G S (m - 1) + 3 ≤ 3 * m + z := by
  obtain ⟨M,hm,hM⟩ := exists_maxOn_of_induce G S
  unfold potential
  rw [← hM]
  exact initial_bound_of_factorCritical fc hS hm htotal hpos


/-- The partition in Lemma 4.4 pays in the entire inactive graph.
It suffices to supply contacts for actual exits to the active set.
Vertices in the other inactive components have no edge to C. -/
theorem paying_partition {I : Type*} [Fintype I] [DecidableEq I] [Nontrivial I]
    (fc : IsFactorCritical G) (hC : C ⊆ S)
    (sep : ∀ x ∈ C, ∀ y ∈ S \ C, ¬ G.Adj x y)
    (conn : (G.induce (C : Set V)).Connected) (B : I → Finset (C : Set V))
    (hne : ∀ c, (B c).Nonempty)
    (contacts : ∀ v : (C : Set V), ∀ w ∉ S, G.Adj v.val w → ∃ c, v ∈ B c) :
    ∃ T : Finset I, T.Nonempty ∧ T ≠ univ ∧
      ∀ a ∈ T, ∀ b ∉ T, ∀ R : Finset (C : Set V), B a ⊆ R → B b ⊆ R →
        ((G.induce (C : Set V)).induce (R : Set (C : Set V))).Connected →
          ∀ n t : ℕ, t ≤ n →
            potential G (S \ R.map (incl C)) (n - t) + (t + 1) ≤ potential G S n := by
  have hex : ∀ v w, w ∉ univ.map (incl C) → G.Adj (incl C v) w → ∃ c, v ∈ B c := by
    intro v w hw hvw
    rw [map_incl_univ] at hw
    exact contacts v w (fun h => sep _ v.property w (mem_sdiff.mpr ⟨h,hw⟩) hvw) hvw
  obtain ⟨T,ht,hne',hsave⟩ := contact_partition (incl C) (fun _ _ h => h) fc conn B hne hex
  refine ⟨T,ht,hne',?_⟩
  intro a ha b hb R hA hB hconn n t ht'
  exact potential_drop hC sep (hsave a ha b hb R hA hB hconn) rfl ht'

/-- The total price of any sequence of ears paid by the potential.
No hypothesis about the final value of the potential is needed. -/
theorem total_paid_cost (fc : IsFactorCritical G)
    {m z : ℕ} (htotal : Fintype.card V = m + z) (hpos : 1 ≤ m)
    (states : ℕ → Finset V) (n t : ℕ → ℕ) (k : ℕ)
    (hroot : states 0 ≠ univ) (hstart : n 0 = m - 1)
    (hstep : ∀ i < k,
      potential G (states (i + 1)) (n (i + 1)) + (t i + 1) ≤ potential G (states i) (n i)) :
    2 * (∑ i ∈ range k, (t i + 1)) + 3 ≤ 3 * m + z := by
  have h := total_ear_cost (fun i => potential G (states i) (n i)) t k hstep
  simp only [hstart] at h
  have hinit := initial_potential fc hroot htotal hpos
  omega

end MAP.Matching
