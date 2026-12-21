/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.FixedLift

/-!
# Attaching true twins using a prescribed matching

Every copy of the contracted vertex except the exposed root receives a
name in X. For a pair of copies use the same name b. For a copy paired
with an outside vertex choose an attachment of that vertex in X. These
choices preserve the matching, while both endpoints of any lost link
have neighbors in the inner expansion.
-/

@[expose] public section
namespace MAP.Twins

open Finset MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V W T : Type*} [DecidableEq V] {G : SimpleGraph V} {X : Finset V} {b : V}
    {K : SimpleGraph W} {H : SimpleGraph T} {r : W} {M : Finset (Sym2 W)}
    {J : Finset T} {q : W → V} {π : T → V} {p : W → T}

/-- The inner expansion supplies X. Every other original name still has
a representative in the lifted graph. -/
theorem attach_surjective (hb : b ∈ X) (hr : q r = b)
    (hJ : J.image π = X) (hkeep : ∀ x ≠ r, q x ≠ b → π (p x) = q x)
    (hcover : ∀ v ∉ X, ∃ x, q x = v) : Function.Surjective π := by
  intro v
  by_cases hv : v ∈ X
  · obtain ⟨t,_,ht⟩ := mem_image.mp (hJ.symm ▸ hv : v ∈ J.image π)
    exact ⟨t,ht⟩
  obtain ⟨x,rfl⟩ := hcover v hv
  have hx : q x ≠ b := fun h => hv (h.symm ▸ hb)
  exact ⟨p x,hkeep x (fun h => hx (h ▸ hr)) hx⟩

variable [Fintype W] [DecidableEq W] [Fintype T] [DecidableEq T]
    [DecidableRel K.Adj] [DecidableRel H.Adj]

/-- A true-twin lift is factor-critical if the new names of the marked
vertices are chosen using their partners in the prescribed matching. -/
theorem factorCritical_attach
    (hc : IsFactorCritical K) (hm : IsEdgeMatching K M)
    (hcov : matchedFinset M = univ.erase r)
    (hb : b ∈ X) (hr : q r = b)
    (hq : ∀ x y, K.Adj x y → q x = q y ∨ G.Adj (q x) (q y) ∨
      (q x = b ∧ ∃ v ∈ X, G.Adj v (q y)) ∨ (q y = b ∧ ∃ v ∈ X, G.Adj v (q x)))
    (hadj : ∀ u v, H.Adj u v ↔ u ≠ v ∧ (π u = π v ∨ G.Adj (π u) (π v)))
    (hj : IsFactorCritical (H.induce (J : Set T))) (hJ : J.image π = X)
    (hinj : ∀ x y, x ≠ r → y ≠ r → p x = p y → x = y)
    (hout : ∀ x ≠ r, p x ∉ J)
    (hsurj : ∀ t ∉ J, ∃ x ≠ r, p x = t)
    (hkeep : ∀ x ≠ r, q x ≠ b → π (p x) = q x)
    (hmark : ∀ x y, x ≠ r → q x = b → s(x,y) ∈ M →
      π (p x) ∈ X ∧ ((q y = b ∧ π (p x) = b) ∨ (q y ≠ b ∧ G.Adj (π (p x)) (q y)))) :
    IsFactorCritical H := by
  have distinct (x y) (hx : x ≠ r) (hy : y ≠ r) (he : K.Adj x y) : p x ≠ p y :=
    fun h => he.ne (hinj x y hx hy h)
  have plain (x y) (hx : x ≠ r) (hy : y ≠ r) (hxb : q x ≠ b) (hyb : q y ≠ b)
      (he : K.Adj x y) : H.Adj (p x) (p y) := by
    refine (hadj _ _).mpr ⟨distinct _ _ hx hy he,?_⟩
    rw [hkeep x hx hxb,hkeep y hy hyb]
    rcases hq x y he with h | h | h | h
    · exact .inl h
    · exact .inr h
    · exact (hxb h.1).elim
    · exact (hyb h.1).elim
  have off (x y) (he : s(x,y) ∈ M) : x ≠ r := by
    have hx : x ∈ matchedFinset M := mem_filter.mpr ⟨mem_univ _,_,he,Sym2.mem_mk_left ..⟩
    rw [hcov] at hx
    exact (mem_erase.mp hx).1
  have marked_pair (x y) (hxb : q x = b) (he : s(x,y) ∈ M) : H.Adj (p x) (p y) := by
    have he' : s(y,x) ∈ M := by rwa [Sym2.eq_swap]
    have hx := off x y he
    have hy := off y x he'
    refine (hadj _ _).mpr ⟨distinct _ _ hx hy (K.mem_edgeFinset.mp (hm.1 he)),?_⟩
    rcases (hmark x y hx hxb he).2 with ⟨hyb,ht⟩ | ⟨hyb,ht⟩
    · have h := (hmark y x hy hyb he').2.resolve_right (fun h => h.1 hxb)
      exact .inl (ht.trans h.2.symm)
    · exact .inr (by rwa [hkeep y hy hyb])
  have pair (x y) (he : s(x,y) ∈ M) : H.Adj (p x) (p y) := by
    have he' : s(y,x) ∈ M := by rwa [Sym2.eq_swap]
    by_cases hxb : q x = b
    · exact marked_pair x y hxb he
    by_cases hyb : q y = b
    · exact (marked_pair y x hyb he').symm
    exact plain x y (off _ _ he) (off _ _ he') hxb hyb (K.mem_edgeFinset.mp (hm.1 he))
  have inner (x) (hx : x ≠ r) (v) (hv : v ∈ X)
      (h : π (p x) = v ∨ G.Adj (π (p x)) v) : ∃ t ∈ J, H.Adj (p x) t := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (hJ.symm ▸ hv : v ∈ J.image π)
    exact ⟨t,ht,(hadj _ _).mpr ⟨fun h => hout x hx (h.symm ▸ ht),h⟩⟩
  have marked (x) (hx : x ≠ r) (hxb : q x = b) : ∃ t ∈ J, H.Adj (p x) t := by
    obtain ⟨y,_,he⟩ := paired_of_covered hcov x (mem_erase.mpr ⟨hx,mem_univ _⟩)
    exact inner x hx _ (hmark x y hx hxb he).1 (.inl rfl)
  have neighbor (x y) (hx : x ≠ r) (hyb : q y = b) (he : K.Adj y x) :
      ∃ t ∈ J, H.Adj (p x) t := by
    by_cases hxb : q x = b
    · exact marked x hx hxb
    rcases hq y x he with h | h | ⟨_,v,hv,hv'⟩ | ⟨h,_⟩
    · exact (hxb (h.symm.trans hyb)).elim
    · exact inner x hx b hb (.inr (by rw [hkeep x hx hxb,← hyb]; exact h.symm))
    · exact inner x hx v hv (.inr (by rw [hkeep x hx hxb]; exact hv'.symm))
    · exact (hxb h).elim
  refine factorCritical_fixed_lift hc hm hcov hj hinj hout hsurj pair ?_
    (fun x he => neighbor x r he.ne.symm hr he)
  intro x y hx hy he
  by_cases hxb : q x = b
  · exact .inr ⟨marked x hx hxb,neighbor y x hy hxb he⟩
  by_cases hyb : q y = b
  · exact .inr ⟨neighbor x y hx hyb he.symm,marked y hy hyb⟩
  exact .inl (plain x y hx hy hxb hyb he)

end MAP.Twins
