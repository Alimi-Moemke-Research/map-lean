/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EarPayment

/-!
# Choosing representatives separately for each contact

A label has a nonempty set of possible representatives. If the union meets
both sides of a cut, we can choose one representative per label and still
meet both sides. No disjointness of the sets of representatives is needed.
-/

@[expose] public section
namespace MAP.Revised

open Finset SimpleGraph MAP.Separator MAP.Gallai MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai

variable {V W I : Type*} [DecidableEq V] [DecidableEq I] [Nontrivial I]

/-- Reserve one label for each side. If the two witnesses use the same
label, choose a representative of any other label first. -/
theorem representatives (B : I → Finset V) (hne : ∀ c, (B c).Nonempty)
    {L : Finset V} {c d : I} {x y : V}
    (hx : x ∈ B c) (hxo : x ∉ L) (hy : y ∈ B d) (hyi : y ∈ L) :
    ∃ r : I → V, (∀ e, r e ∈ B e) ∧ (∃ e, r e ∉ L) ∧ ∃ e, r e ∈ L := by
  choose r hr using hne
  have two : ∃ a b : I, a ≠ b ∧ (∃ u ∈ B a, u ∉ L) ∧ ∃ v ∈ B b, v ∈ L := by
    by_cases h : c = d
    · subst d
      obtain ⟨e,he⟩ := exists_ne c
      by_cases hside : r e ∈ L
      · exact ⟨c,e,Ne.symm he,⟨x,hx,hxo⟩,r e,hr e,hside⟩
      · exact ⟨e,c,he,⟨r e,hr e,hside⟩,y,hy,hyi⟩
    · exact ⟨c,d,h,⟨x,hx,hxo⟩,y,hy,hyi⟩
  obtain ⟨a,b,hab,⟨u,hu,hout⟩,v,hv,hin⟩ := two
  refine ⟨fun e => if e = a then u else if e = b then v else r e, ?_,
    ⟨a,by simpa using hout⟩,⟨b,by simpa [Ne.symm hab] using hin⟩⟩
  intro e
  dsimp only
  split
  · subst e; exact hu
  split
  · subst e; exact hv
  · exact hr e

variable [Fintype V] [Fintype W] [DecidableEq W] [Fintype I]
    {J : SimpleGraph V} [DecidableRel J.Adj] {G : SimpleGraph W} [DecidableRel G.Adj]

/-- The portion of the exchange theorem needed by the ear argument.
Unassigned components of the barrier play no role. -/
def BalancedCuts (J : SimpleGraph V) [DecidableRel J.Adj] : Prop :=
  ∀ i ∉ gallaiD J, ∃ (A R : Finset V) (D : Finset (Finset V)) (F : Finset V)
    (H : Finset (Finset V)), Barrier J i A R D ∧ F ⊆ A ∧ F.Nonempty ∧ H ⊆ D ∧
    (∀ L ∈ H, neighborhood J L ⊆ F) ∧ F.card = H.card ∧
    ∀ L ∈ H, ∀ v ∈ L, ∀ u ∉ L, J.Adj u v → Allowed J u v

/-- Lemma 6.2 in a single component of the inactive graph. -/
theorem contact_partition {C : Type*} [Fintype C] [DecidableEq C] [Nontrivial C]
    (f : V ↪ W) (adj : ∀ a b, G.Adj (f a) (f b) → J.Adj a b)
    (fc : IsFactorCritical G) (cuts : BalancedCuts J) (B : C → Finset V)
    (hne : ∀ c, (B c).Nonempty)
    (contacts : ∀ v w, w ∉ univ.map f → G.Adj (f v) w → ∃ c, v ∈ B c) :
    ∃ T : Finset C, T.Nonempty ∧ T ≠ univ ∧
      ∀ a ∈ T, ∀ b ∉ T, ∀ U : Finset V, B a ⊆ U → B b ⊆ U →
        (J.induce (U : Set V)).Connected → Saves J U := by
  obtain ⟨c,d,hcd⟩ := exists_pair_ne C
  have hproper : ({c} : Finset C) ≠ univ := fun h =>
    hcd (mem_singleton.mp (show d ∈ ({c} : Finset C) by rw [h]; exact mem_univ _)).symm
  obtain ⟨i,hi⟩ := hne c
  by_cases hex : i ∈ gallaiD J
  · obtain ⟨M,hm,hmiss⟩ := (mem_gallaiD_iff J i).mp hex
    refine ⟨{c},singleton_nonempty _,hproper,?_⟩
    intro a ha b _ U hU _ _
    rw [mem_singleton.mp ha] at hU
    exact ⟨M,hm,.inl ⟨i,hU hi,hmiss⟩⟩
  obtain ⟨A,R,D,F,H,hb,hF,hneF,hsub,he,hcard,hal⟩ := cuts i hex
  have hd (L) (hL : L ∈ H) : Disjoint F L :=
    (hb.ad.mono_left hF).mono_right fun _ hx => mem_biUnion.mpr ⟨L,hsub hL,hx⟩
  obtain ⟨L,hL,j,hj,w,hw,hjw⟩ := external_exit (H := H) f adj fc
    (fun _ hx _ hy hn => hb.pairwise (hsub hx) (hsub hy) hn) hd
    (fun _ h => hb.odd _ (hsub h)) he hneF hcard.le
  obtain ⟨c',hc'⟩ := contacts j w hw hjw
  obtain ⟨r,hr,⟨a,ha⟩,b,hb'⟩ :=
    representatives B hne hi (hb.avoids (hsub hL)) hc' hj
  let T := univ.filter fun e => r e ∈ L
  have hnot : a ∉ T := fun h => ha (mem_filter.mp h).2
  refine ⟨T,⟨b,mem_filter.mpr ⟨mem_univ _,hb'⟩⟩,
    fun h => hnot (by rw [h]; exact mem_univ _),?_⟩
  intro e he' g hg U heu hgu conn
  exact saves_of_crossing (hal L hL) conn (hgu (hr g))
    (fun h => hg (mem_filter.mpr ⟨mem_univ _,h⟩)) (heu (hr e)) (mem_filter.mp he').2

end MAP.Revised
