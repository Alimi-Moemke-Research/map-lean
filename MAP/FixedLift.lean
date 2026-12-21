/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EarDecomposition

/-!
# Lifting a fixed pairing through an expansion of the root

Fix the image of each nonroot vertex before constructing the odd ears.
The matched edges survive. Where a link between successive matched pairs
does not survive, both ends have attachments in the expanded root. Cutting
at these links therefore leaves even runs with old attachments.
-/

@[expose] public section
namespace MAP.Matching

open Finset
open Cslib.Combinatorics.HamiltonianAndGallai

variable {W T : Type*} {K : SimpleGraph W} {H : SimpleGraph T} {r b : W}
    {M N : Finset (Sym2 W)} {J F : Finset T} {p : W → T}

/-- The first run still needs its left attachment. All other runs have
both attachments. The concatenation uses every new representative once. -/
private theorem split_pairs {L : List W}
    (hpair : ∀ x y, s(x,y) ∈ M → H.Adj (p x) (p y))
    (hlink : ∀ x y, s(x,y) ∈ N → x ≠ r → y ≠ r →
      H.Adj (p x) (p y) ∨ (∃ u ∈ F, H.Adj (p x) u) ∧ (∃ v ∈ F, H.Adj (p y) v))
    (hexit : ∀ x, s(x,b) ∈ N → x ≠ r → ∃ t ∈ F, H.Adj (p x) t)
    (hpath : AlternatingPairs M N b L) (hoff : ∀ x ∈ L, x ≠ r) :
    ∃ (d : T) (l : List T) (runs : List (List T)),
      L.map p = (d :: l) ++ runs.flatten ∧ Even (d :: l).length ∧
      (∃ v ∈ F, ((d :: l) ++ [v]).IsChain H.Adj) ∧
      ∀ R ∈ runs, Even R.length ∧ ∃ a ∈ F, ∃ c ∈ F, (a :: (R ++ [c])).IsChain H.Adj := by
  induction hpath with
  | @last x y hxy hyb =>
    obtain ⟨v,hv,hyv⟩ := hexit y hyb (hoff _ (by simp))
    exact ⟨p x,[p y],[],rfl,⟨1,rfl⟩,⟨v,hv,List.isChain_cons_cons.mpr
      ⟨hpair x y hxy,List.isChain_pair.mpr hyv⟩⟩,by simp⟩
  | @step x y z L hxy hyz _ ih =>
    obtain ⟨d,l,runs,hmap,he,⟨v,hv,hvpath⟩,hrest⟩ :=
      ih (fun w hw => hoff _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
    obtain ⟨rfl,_⟩ := List.cons.inj hmap
    rcases hlink y z hyz (hoff _ (by simp)) (hoff _ (by simp)) with h | ⟨⟨a,ha,hya⟩,c,hc,hzc⟩
    · refine ⟨p x,p y :: p z :: l,runs,?_,?_,⟨v,hv,?_⟩,hrest⟩
      · exact congrArg (fun l => p x :: p y :: l) hmap
      · simp only [Nat.even_iff,List.length_cons] at he ⊢
        omega
      · exact List.isChain_cons_cons.mpr ⟨hpair x y hxy,
          List.isChain_cons_cons.mpr ⟨h,hvpath⟩⟩
    · refine ⟨p x,[p y],(p z :: l) :: runs,?_,⟨1,rfl⟩,⟨a,ha,?_⟩,?_⟩
      · exact congrArg (fun l => p x :: p y :: l) hmap
      · exact List.isChain_cons_cons.mpr ⟨hpair x y hxy,List.isChain_pair.mpr hya⟩
      · intro R hR
        rcases List.mem_cons.mp hR with rfl | hR
        · exact ⟨he,c,hc,v,hv,List.isChain_cons_cons.mpr ⟨hzc.symm,hvpath⟩⟩
        · exact hrest R hR

variable [Fintype W] [DecidableEq W] [Fintype T] [DecidableEq T]
    [DecidableRel K.Adj] [DecidableRel H.Adj] {S U : Finset W}

/-- Lift one ear. Its old vertices are represented by the root set
together with the images of the previously used nonroot vertices. -/
private theorem fixed_step
    (hinj : ∀ x y, x ≠ r → y ≠ r → p x = p y → x = y)
    (hout : ∀ x ≠ r, p x ∉ J)
    (hpair : ∀ x y, s(x,y) ∈ M → H.Adj (p x) (p y))
    (hlink : ∀ x y, x ≠ r → y ≠ r → K.Adj x y →
      H.Adj (p x) (p y) ∨ (∃ u ∈ J, H.Adj (p x) u) ∧ (∃ v ∈ J, H.Adj (p y) v))
    (hroot : ∀ x, K.Adj r x → ∃ t ∈ J, H.Adj (p x) t)
    (step : EarStep K M S U) (hr : r ∈ S)
    (hs : IsFactorCritical (H.induce (↑(J ∪ (S.erase r).image p) : Set T))) :
    IsFactorCritical (H.induce (↑(J ∪ (U.erase r).image p) : Set T)) := by
  obtain ⟨a,ha,b,hb,x,L,hax,hn,hd,rfl,N,hN,hpath⟩ := step
  let F := J ∪ (S.erase r).image p
  have hoff (y) (hy : y ∈ x :: L) : y ≠ r :=
    fun h => disjoint_left.mp hd (h.symm ▸ hr) (List.mem_toFinset.mpr hy)
  have inside {y} (h : ∃ t ∈ J, H.Adj (p y) t) : ∃ t ∈ F, H.Adj (p y) t := by
    obtain ⟨t,ht,he⟩ := h
    exact ⟨t,mem_union_left _ ht,he⟩
  have attach (y z : W) (hy : y ≠ r) (hz : z ∈ S) (he : K.Adj y z) :
      ∃ t ∈ F, H.Adj (p y) t := by
    by_cases hzr : z = r
    · subst z
      exact inside (hroot y he.symm)
    rcases hlink y z hy hzr he with h | h
    · exact ⟨p z,mem_union_right _ (mem_image_of_mem p (mem_erase.mpr ⟨hzr,hz⟩)),h⟩
    · exact inside h.1
  have link (y z) (he : s(y,z) ∈ N) (hy : y ≠ r) (hz : z ≠ r) :
      H.Adj (p y) (p z) ∨ (∃ u ∈ F, H.Adj (p y) u) ∧ (∃ v ∈ F, H.Adj (p z) v) :=
    (hlink y z hy hz (K.mem_edgeFinset.mp (hN.1 he))).imp_right
      (fun h => ⟨inside h.1,inside h.2⟩)
  obtain ⟨d,l,runs,hmap,he,⟨v,hv,hvpath⟩,hrest⟩ := split_pairs hpair link
    (fun y he hy => attach y b hy hb (K.mem_edgeFinset.mp (hN.1 he))) hpath hoff
  obtain ⟨rfl,_⟩ := List.cons.inj hmap
  obtain ⟨u,hu,hxu⟩ := attach x a (hoff x List.mem_cons_self) ha hax.symm
  have hnew : Disjoint F ((x :: L).map p).toFinset := by
    refine disjoint_right.mpr ?_
    intro z hz h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    obtain ⟨w,hw,heq⟩ := mem_image.mp ((mem_union.mp h).resolve_left (hout y (hoff y hy)))
    obtain ⟨hwr,hw⟩ := mem_erase.mp hw
    obtain rfl := hinj w y hwr (hoff y hy) heq
    exact disjoint_left.mp hd hw (List.mem_toFinset.mpr hy)
  have hn' : ((x :: L).map p).Nodup :=
    hn.map_on (fun y hy z hz => hinj y z (hoff y hy) (hoff z hz))
  have hrL := disjoint_left.mp hd hr
  rw [erase_union_distrib,erase_eq_of_notMem hrL,image_union,← union_assoc,← List.toFinset_map]
  have hflat : (x :: L).map p = ((p x :: l) :: runs).flatten := hmap
  rw [hflat] at hnew hn' ⊢
  refine factorCritical_add_runs hs hnew hn' ?_
  intro R hR _
  rcases List.mem_cons.mp hR with rfl | hR
  · exact ⟨he,u,hu,v,hv,List.isChain_cons_cons.mpr ⟨hxu.symm,hvpath⟩⟩
  · exact hrest R hR

/-- Replace r by a factor-critical set J and fix all representatives
outside J using a matching that misses only r. Edges of the matching
must survive. Other edges may be lost when both ends can attach to J.
The value of p at the root itself is immaterial. -/
theorem factorCritical_fixed_lift
    (hc : IsFactorCritical K) (hm : IsEdgeMatching K M)
    (hcov : matchedFinset M = univ.erase r)
    (hj : IsFactorCritical (H.induce (J : Set T)))
    (hinj : ∀ x y, x ≠ r → y ≠ r → p x = p y → x = y)
    (hout : ∀ x ≠ r, p x ∉ J)
    (hsurj : ∀ t ∉ J, ∃ x ≠ r, p x = t)
    (hpair : ∀ x y, s(x,y) ∈ M → H.Adj (p x) (p y))
    (hlink : ∀ x y, x ≠ r → y ≠ r → K.Adj x y →
      H.Adj (p x) (p y) ∨ (∃ u ∈ J, H.Adj (p x) u) ∧ (∃ v ∈ J, H.Adj (p y) v))
    (hroot : ∀ x, K.Adj r x → ∃ t ∈ J, H.Adj (p x) t) :
    IsFactorCritical H := by
  have go {S : Finset W} (path : Relation.ReflTransGen (EarStep K M) {r} S) :
      r ∈ S ∧ IsFactorCritical (H.induce (↑(J ∪ (S.erase r).image p) : Set T)) := by
    induction path with
    | refl => exact ⟨mem_singleton_self _,by rwa [Finset.erase_singleton, image_empty, union_empty]⟩
    | tail _ step ih =>
      exact ⟨step.strict.1 ih.1,fixed_step hinj hout hpair hlink hroot step ih.1 ih.2⟩
  have hu := (go (ear_decomposition hc r hm hcov)).2
  have hfull : J ∪ (univ.erase r).image p = univ := by
    refine eq_univ_of_forall fun t => ?_
    by_cases h : t ∈ J
    · exact mem_union_left _ h
    obtain ⟨x,hx,rfl⟩ := hsurj t h
    exact mem_union_right _ (mem_image_of_mem p (mem_erase.mpr ⟨hx,mem_univ _⟩))
  rw [hfull] at hu
  obtain ⟨⟨t,_⟩,hdel⟩ := (factorCritical_induce_iff H univ).mp hu
  exact (factorCritical_iff H).mpr ⟨⟨t⟩,fun v => hdel v (mem_univ _)⟩

end MAP.Matching
