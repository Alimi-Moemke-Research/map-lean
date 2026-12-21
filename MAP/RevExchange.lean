/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic

/-!
# Exchanging component assignments in a sink strongly connected component

An arc from a to b lets b take over the component assigned to a.
A path from u to v moves the vacancy at v back to u. Closing the
path by one formal arc gives a permutation. Its value at u is v
and is the only value for which no adjacency is required.
-/

@[expose] public section
namespace MAP.RevExchange

open Finset Relation

variable {V : Type*} {R : V → V → Prop} {S : Finset V} {u v : V}

/-- No arc with tail in S leaves S. -/
def Closed (R : V → V → Prop) (S : Finset V) : Prop :=
  ∀ a ∈ S, ∀ b, R a b → b ∈ S

theorem Closed.reach (h : Closed R S) (hu : u ∈ S) (hp : ReflTransGen R u v) : v ∈ S := by
  induction hp with
  | refl => exact hu
  | tail _ hab ih => exact h _ ih _ hab

/-- A nonempty strongly connected set with no outgoing arc. -/
structure Sink (R : V → V → Prop) (F : Finset V) : Prop where
  nonempty : F.Nonempty
  closed : Closed R F
  strong : ∀ u ∈ F, ∀ v ∈ F, ReflTransGen R u v

/-- Minimize the size of the reachable set over all starting vertices.
Every vertex in the resulting set reaches the same set. -/
theorem exists_sink (hs : S.Nonempty) (hc : Closed R S) : ∃ F ⊆ S, Sink R F := by
  classical
  let T (a : V) := S.filter (ReflTransGen R a)
  obtain ⟨x,hx,hmin⟩ := S.exists_min_image (fun a => (T a).card) hs
  have sub : T x ⊆ S := filter_subset _ _
  refine ⟨T x,sub,⟨x,mem_filter.mpr ⟨hx,.refl⟩⟩,?_,?_⟩
  · intro a ha b hab
    obtain ⟨ha',hp⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hc _ ha' _ hab,hp.tail hab⟩
  · intro a ha b hb
    have ht : T a ⊆ T x := by
      intro c h
      obtain ⟨hc',hp⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨hc',(mem_filter.mp ha).2.trans hp⟩
    have eq := eq_of_subset_of_card_le ht (hmin _ (sub ha))
    exact (mem_filter.mp (show b ∈ T a by rw [eq]; exact hb)).2

/-- Stop at the first visit to v. The preceding path avoids v. -/
private theorem before_target (hne : u ≠ v) (hp : ReflTransGen R u v) :
    ∃ z, ReflTransGen (fun a b => R a b ∧ b ≠ v) u z ∧ R z v := by
  by_contra hn
  have avoid {w} (hw : ReflTransGen R u w) :
      w ≠ v ∧ ReflTransGen (fun a b => R a b ∧ b ≠ v) u w := by
    induction hw with
    | refl => exact ⟨hne,.refl⟩
    | @tail a b _ hab ih =>
      have h : b ≠ v := fun e => hn ⟨a,ih.2,e ▸ hab⟩
      exact ⟨h,ih.2.tail ⟨hab,h⟩⟩
  exact (avoid hp).1 rfl

variable [DecidableEq V]

/-- Rotate assignments along a directed path. Deleting its last vertex
before the recursive call ensures the path has no repeated vertex. -/
theorem shift (hc : Closed R S) (hl : ∀ a ∈ S, R a a)
    (hu : u ∈ S) (hp : ReflTransGen R u v) :
    ∃ σ : Equiv.Perm V, σ u = v ∧ (∀ a ∈ S, a ≠ u → R (σ a) a) ∧
      ∀ a ∉ S, σ a = a := by
  induction S using Finset.strongInductionOn generalizing R v with
  | _ S ih =>
    by_cases huv : u = v
    · exact ⟨Equiv.refl _,huv,fun a ha _ => hl a ha,fun _ _ => rfl⟩
    have hv := hc.reach hu hp
    obtain ⟨z,hz,hzv⟩ := before_target huv hp
    let R' (a b : V) := R a b ∧ b ≠ v
    have hc' : Closed R' (S.erase v) := fun a ha b h =>
      mem_erase.mpr ⟨h.2,hc a (mem_erase.mp ha).2 b h.1⟩
    have hl' : ∀ a ∈ S.erase v, R' a a := fun a ha =>
      ⟨hl a (mem_erase.mp ha).2,(mem_erase.mp ha).1⟩
    obtain ⟨τ,hτ,ht,hfix⟩ := ih _ (erase_ssubset hv) hc' hl' (mem_erase.mpr ⟨huv,hu⟩) hz
    refine ⟨(Equiv.swap u v).trans τ,?_,?_,?_⟩
    · rw [Equiv.trans_apply,Equiv.swap_apply_left]
      exact hfix _ (notMem_erase _ _)
    · intro a ha hau
      by_cases hav : a = v
      · subst a
        rwa [Equiv.trans_apply,Equiv.swap_apply_right,hτ]
      · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hau hav]
        exact (ht _ (mem_erase.mpr ⟨hav,ha⟩) hau).1
    · intro a ha
      rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne
        (show a ≠ u from fun e => ha (e ▸ hu)) (show a ≠ v from fun e => ha (e ▸ hv))]
      exact hfix _ (fun h => ha (mem_erase.mp h).2)

variable {K : Type*} [DecidableEq K] {N : K → Finset V}
    {f : V → K} {F A : Finset V} {H D : Finset K}

/-- The incidence bijections in the exchange formula of Section 3. -/
def Exchanges (N : K → Finset V) (F : Finset V) (H : Finset K) : Prop :=
  ∀ u ∈ F, ∀ L ∈ H, ∃ g : ↥(F.erase u) ≃ ↥(H.erase L), ∀ a, a.val ∈ N (g a).val

/-- Apply the path shift in the sink to the original assignment. -/
theorem exchange (hs : Sink (fun a b => b ∈ N (f a)) F)
    (hi : Set.InjOn f F) (hn : ∀ a ∈ F, a ∈ N (f a)) :
    Exchanges N F (F.image f) := by
  intro u hu L hL
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hL
  obtain ⟨σ,hσ,hmove,hfix⟩ := shift hs.closed hn hu (hs.strong _ hu _ hv)
  have hmem {a} (ha : a ∈ F) : σ a ∈ F := by
    by_contra hb
    exact hb (by rw [σ.injective (hfix _ hb)]; exact ha)
  have htarget (a : ↥(F.erase u)) : f (σ a.val) ∈ (F.image f).erase (f v) := by
    obtain ⟨hne,ha⟩ := mem_erase.mp a.property
    refine mem_erase.mpr ⟨?_,mem_image_of_mem f (hmem ha)⟩
    exact fun e => hne (σ.injective ((hi (hmem ha) hv e).trans hσ.symm))
  let g : ↥(F.erase u) → ↥((F.image f).erase (f v)) := fun a => ⟨_,htarget a⟩
  have hg : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card g).mpr
    constructor
    · intro a b hab
      exact Subtype.ext (σ.injective (hi (hmem (mem_erase.mp a.property).2)
        (hmem (mem_erase.mp b.property).2) (congrArg Subtype.val hab)))
    · rw [Fintype.card_coe,Fintype.card_coe,card_erase_of_mem hu,
        card_erase_of_mem (mem_image_of_mem f hv),card_image_of_injOn hi]
  exact ⟨Equiv.ofBijective g hg,fun a =>
    hmove _ (mem_erase.mp a.property).2 (mem_erase.mp a.property).1⟩

/-- Select the matched components of a sink and remember how their
original assignment was witnessed, for instance by a matching edge.
Unassigned components of D play no role in the exchange. -/
theorem select (hA : A.Nonempty) (hN : ∀ L ∈ D, N L ⊆ A)
    (p : ↥A → ↥D) (hi : Function.Injective p)
    (hn : ∀ a, a.val ∈ N (p a).val)
    {P : V → K → Prop} (hp : ∀ a, P a.val (p a).val) :
    ∃ F ⊆ A, ∃ H ⊆ D, F.Nonempty ∧ (∀ L ∈ H, N L ⊆ F) ∧
      (∃ e : ↥F ≃ ↥H, ∀ a, P a.val (e a).val) ∧ Exchanges N F H := by
  obtain ⟨x,hx⟩ := hA
  let f (a : V) := if ha : a ∈ A then (p ⟨a,ha⟩).val else (p ⟨x,hx⟩).val
  have hf {a : V} (ha : a ∈ A) : f a = (p ⟨a,ha⟩).val := dite_eq_left ha
  have hmem {a : V} (ha : a ∈ A) : f a ∈ D := by rw [hf ha]; exact (p _).property
  have hcl : Closed (fun a b => b ∈ N (f a)) A :=
    fun _ ha _ hb => hN _ (hmem ha) hb
  obtain ⟨F,hF,hs⟩ := exists_sink ⟨x,hx⟩ hcl
  have hinj : Set.InjOn f F := by
    intro a ha b hb he
    rw [hf (hF ha),hf (hF hb)] at he
    exact congrArg Subtype.val (hi (Subtype.ext he))
  refine ⟨F,hF,F.image f,?_,hs.nonempty,?_,?_,exchange hs hinj ?_⟩
  · intro L hL
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hL
    exact hmem (hF ha)
  · intro L hL
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hL
    exact fun _ hb => hs.closed _ ha _ hb
  · let g : ↥F → ↥(F.image f) := fun a => ⟨_,mem_image_of_mem f a.property⟩
    have hg : Function.Bijective g := by
      apply (Fintype.bijective_iff_injective_and_card g).mpr
      exact ⟨fun a b h => Subtype.ext (hinj a.property b.property (congrArg Subtype.val h)),
        by rw [Fintype.card_coe,Fintype.card_coe,card_image_of_injOn hinj]⟩
    refine ⟨Equiv.ofBijective g hg,fun a => ?_⟩
    change P a.val (f a.val)
    rw [hf (hF a.property)]
    exact hp ⟨a.val,hF a.property⟩
  · intro a ha
    rw [hf (hF ha)]
    exact hn ⟨a,hF ha⟩

end MAP.RevExchange
