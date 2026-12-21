/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EarDecomposition

/-!
# Lifting a contraction along the surviving alternating suffix

Follow the alternating path backwards from the vertex to be exposed.
Every two steps either move the unmatched vertex back by one pair,
or attach it to the inner graph. In the latter case the old matching
can be kept everywhere else. No ear decomposition of the quotient
is needed.
-/

@[expose] public section
namespace MAP.RevLift

open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

variable {W T : Type*} [Fintype W] [DecidableEq W] [Fintype T] [DecidableEq T]
    {K : SimpleGraph W} [DecidableRel K.Adj]
    {H : SimpleGraph T} [DecidableRel H.Adj]
    {M N : Finset (Sym2 W)} {U : Finset W} {J : Finset T}
    {r x : W} {p : W → T}

omit [Fintype W] [Fintype T] in
private theorem image_pair {x y : W} (hx : x ∈ U) (hy : y ∈ U) :
    U.image p = {p x,p y} ∪ (U \ {x,y}).image p := by
  have hs : ({x,y} : Finset W) ⊆ U := insert_subset hx (singleton_subset_iff.mpr hy)
  calc
    _ = (({x,y} : Finset W) ∪ (U \ {x,y})).image p := by rw [union_sdiff_of_subset hs]
    _ = _ := by rw [image_union, image_insert, image_singleton]

omit [Fintype T] [Fintype W] [DecidableEq W] in
private theorem fresh {x : W}
    (hinj : ∀ a b, a ≠ r → b ≠ r → p a = p b → a = b)
    (hoff : ∀ v ∈ U, v ≠ r)
    (hx : x ≠ r) (hn : x ∉ U) : p x ∉ U.image p := by
  intro h
  obtain ⟨v,hv,he⟩ := mem_image.mp h
  exact hn (hinj _ _ (hoff v hv) hx he ▸ hv)

/-- On every union of intact pairs, use their images as the matching. -/
private theorem keep_pairs
    (hm : IsEdgeMatching K M)
    (hinj : ∀ a b, a ≠ r → b ≠ r → p a = p b → a = b)
    (hpair : ∀ a b, s(a,b) ∈ M → H.Adj (p a) (p b))
    (hoff : ∀ v ∈ U, v ≠ r)
    (hu : Paired M U) : Matchable H (U.image p) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · rw [image_empty]
      exact ⟨∅,⟨empty_subset _,fun _ h => (notMem_empty _ h).elim⟩,by simp [matchedFinset]⟩
    obtain ⟨y,hy,hxy⟩ := hu x hx
    have hs : ({x,y} : Finset W) ⊆ U := insert_subset hx (singleton_subset_iff.mpr hy)
    have hsub : U \ {x,y} ⊂ U := sdiff_ssubset hs (by simp)
    have ho (v) (hv : v ∈ U \ {x,y}) := hoff v (mem_sdiff.mp hv).1
    rw [image_pair hx hy]
    refine (matchable_pair (hpair x y hxy)).union
      (ih _ hsub ho (paired_sdiff hm hu (paired_pair hxy))) ?_
    exact disjoint_insert_left.mpr ⟨fresh hinj ho (hoff x hx) (by simp),
      disjoint_singleton_left.mpr (fresh hinj ho (hoff y hy) (by simp))⟩

/-- Traverse pairs backwards, starting with x. When the edge out of its
partner is lost, attach that partner to J and retain the other pairs.
The hypothesis on N only concerns vertices still on the unvisited side. -/
private theorem repair_suffix
    (hm : IsEdgeMatching K M) (hn : IsEdgeMatching K N)
    (hj : IsFactorCritical (H.induce (J : Set T)))
    (hinj : ∀ a b, a ≠ r → b ≠ r → p a = p b → a = b)
    (hout : ∀ a ≠ r, p a ∉ J)
    (hpair : ∀ a b, s(a,b) ∈ M → H.Adj (p a) (p b))
    (hnext : ∀ a b, a ≠ r → s(a,b) ∈ N →
      (b ≠ r ∧ H.Adj (p a) (p b)) ∨ ∃ t ∈ J, H.Adj (p a) t)
    (hoff : ∀ v ∈ U, v ≠ r)
    (hu : Paired M U) (hx : x ∈ U)
    (hmiss : ∀ w ∈ U, s(x,w) ∉ N)
    (hcover : ∀ v ∈ U, v ≠ x → ∃ w, (w ∈ U ∨ w = r) ∧ s(v,w) ∈ N) :
    Matchable H (J ∪ (U.erase x).image p) := by
  induction U using Finset.strongInductionOn generalizing x with
  | _ U ih =>
    obtain ⟨y,hy,hxy⟩ := hu x hx
    have hyx := (K.mem_edgeFinset.mp (hm.1 hxy)).ne.symm
    obtain ⟨z,hz,hyz⟩ := hcover y hy hyx
    let R := U \ {x,y}
    have hs : ({x,y} : Finset W) ⊆ U := insert_subset hx (singleton_subset_iff.mpr hy)
    have hsub : R ⊂ U := sdiff_ssubset hs (by simp)
    have hr := paired_sdiff hm hu (paired_pair hxy)
    have ho (v) (hv : v ∈ R) := hoff v (mem_sdiff.mp hv).1
    have hyJ := hout y (hoff y hy)
    have hyR : p y ∉ R.image p := fresh hinj ho (hoff y hy) (by simp [R])
    have hd : Disjoint J (R.image p) := by
      refine disjoint_right.mpr ?_
      intro t ht
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
      exact hout v (ho v hv)
    have hset : U.erase x = insert y R := by
      ext w
      by_cases hw : w = y
      · subst w
        simp [hy,hyx]
      · simp [R,hw,and_comm]
    rw [hset,image_insert]
    rcases hnext y z (hoff y hy) hyz with ⟨hzr,hlink⟩ | ⟨t,ht,hat⟩
    · have hzu := hz.resolve_right hzr
      have hzx : z ≠ x := by
        intro h
        subst z
        exact hmiss y hy (by rwa [Sym2.eq_swap])
      have hzy := (K.mem_edgeFinset.mp (hn.1 hyz)).ne.symm
      have hzR : z ∈ R := mem_sdiff.mpr ⟨hzu,by simp [hzx,hzy]⟩
      have hmiss' (w) (hw : w ∈ R) (hzw : s(z,w) ∈ N) : False := by
        have h := edgeMatching_eq_of_mk_mem hn hzw (show s(z,y) ∈ N by rwa [Sym2.eq_swap])
        exact (mem_sdiff.mp hw).2 (by simp [h])
      have hcover' (v) (hv : v ∈ R) (hvz : v ≠ z) :
          ∃ w, (w ∈ R ∨ w = r) ∧ s(v,w) ∈ N := by
        obtain ⟨hvu,hvxy⟩ := mem_sdiff.mp hv
        obtain ⟨w,hw,hvw⟩ := hcover v hvu (fun h => hvxy (by simp [h]))
        refine ⟨w,hw.imp_left (fun hwu => mem_sdiff.mpr ⟨hwu,?_⟩),hvw⟩
        intro hw'
        rw [Sym2.eq_swap] at hvw
        rcases mem_insert.mp hw' with rfl | hw'
        · exact hmiss v hvu hvw
        · obtain rfl := mem_singleton.mp hw'
          exact hvz (edgeMatching_eq_of_mk_mem hn hvw hyz)
      have hi := ih R hsub ho hr hzR hmiss' hcover'
      have him : R.image p = insert (p z) ((R.erase z).image p) := by
        rw [← image_insert,insert_erase hzR]
      have hzf : p z ∉ (R.erase z).image p :=
        fresh hinj (fun v hv => ho v (mem_erase.mp hv).2) hzr (notMem_erase _ _)
      have hyf : p y ∉ (R.erase z).image p :=
        fun h => hyR (image_mono p (erase_subset _ _) h)
      have hdis : Disjoint ({p y,p z} : Finset T) (J ∪ (R.erase z).image p) := by
        simp [disjoint_insert_left,hyJ,hout z hzr,hyf,hzf]
      rw [him]
      simpa only [insert_union,singleton_union,union_insert] using
        (matchable_pair hlink).union hi hdis
    · apply matchable_attach hj ht (disjoint_insert_right.mpr ⟨hyJ,hd⟩)
      simpa only [insert_union,singleton_union] using (matchable_pair hat.symm).union
        (keep_pairs hm hinj hpair ho hr)
        (disjoint_insert_left.mpr ⟨disjoint_left.mp hd ht,disjoint_singleton_left.mpr hyR⟩)


/-- Replace r by a factor-critical induced graph J. The images of all
edges of M must survive. At each other edge, every endpoint not at r
must either retain the edge or have an attachment in J. -/
theorem factorCritical_suffix_lift
    (hc : IsFactorCritical K) (hm : IsEdgeMatching K M)
    (hcov : matchedFinset M = univ.erase r)
    (hj : IsFactorCritical (H.induce (J : Set T)))
    (hinj : ∀ a b, a ≠ r → b ≠ r → p a = p b → a = b)
    (hout : ∀ a ≠ r, p a ∉ J)
    (hsurj : ∀ t ∉ J, ∃ a ≠ r, p a = t)
    (hpair : ∀ a b, s(a,b) ∈ M → H.Adj (p a) (p b))
    (hnext : ∀ a b, a ≠ r → K.Adj a b →
      (b ≠ r ∧ H.Adj (p a) (p b)) ∨ ∃ t ∈ J, H.Adj (p a) t) :
    IsFactorCritical H := by
  obtain ⟨⟨t,_⟩,hdel⟩ := (factorCritical_induce_iff H J).mp hj
  let U := univ.erase r
  have hoff (v) (hv : v ∈ U) := (mem_erase.mp hv).1
  have hu : Paired M U := paired_of_covered hcov
  have hfull : J ∪ U.image p = univ := by
    refine eq_univ_of_forall fun v => ?_
    by_cases h : v ∈ J
    · exact mem_union_left _ h
    obtain ⟨a,ha,rfl⟩ := hsurj v h
    exact mem_union_right _ (mem_image_of_mem p (mem_erase.mpr ⟨ha,mem_univ _⟩))
  have hd : Disjoint J (U.image p) := by
    refine disjoint_right.mpr ?_
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact hout _ (hoff _ hw)
  refine (factorCritical_iff H).mpr ⟨⟨t⟩,?_⟩
  intro v
  change Matchable H (univ.erase v)
  rw [← hfull,erase_union_distrib]
  by_cases hv : v ∈ J
  · rw [erase_eq_of_notMem (disjoint_left.mp hd hv)]
    have hi : Matchable H (J.erase v) := hdel v hv
    exact hi.union (keep_pairs hm hinj hpair hoff hu) (hd.mono_left (erase_subset _ _))
  obtain ⟨x,hx,rfl⟩ := hsurj v hv
  have hxU : x ∈ U := mem_erase.mpr ⟨hx,mem_univ _⟩
  have him : (U.image p).erase (p x) = (U.erase x).image p := by
    rw [show U.image p = insert (p x) ((U.erase x).image p) by
      rw [← image_insert,insert_erase hxU]]
    exact erase_insert (fresh hinj (fun v hv => hoff v (mem_erase.mp hv).2) hx (notMem_erase _ _))
  rw [erase_eq_of_notMem hv,him]
  obtain ⟨N,hn,hN⟩ := ((factorCritical_iff K).mp hc).2 x
  refine repair_suffix hm hn hj hinj hout hpair
    (fun a b ha hab => hnext a b ha (K.mem_edgeFinset.mp (hn.1 hab))) hoff hu hxU ?_ ?_
  · intro w _ hw
    have h : x ∈ matchedFinset N := mem_filter.mpr ⟨mem_univ _,_,hw,Sym2.mem_mk_left ..⟩
    rw [hN] at h
    exact notMem_erase _ _ h
  · intro w _ hw
    obtain ⟨z,_,he⟩ := paired_of_covered hN w (mem_erase.mpr ⟨hw,mem_univ _⟩)
    exact ⟨z,or_iff_not_imp_right.mpr (fun hz => mem_erase.mpr ⟨hz,mem_univ _⟩),he⟩

end MAP.RevLift
