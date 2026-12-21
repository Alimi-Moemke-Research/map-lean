/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Protection
public import MAP.FirstCycleCount

/-!
# The two matchings on a cycle of endpoint pairs

A cycle missing the root is a union of whole inactive blocks. Its two
matchings cover the same set of points, including both copies of each
singleton block. With no flags set, each point on the cycle admits only
one original vertex.
-/

@[expose] public section
namespace MAP.Endpoint.Cycle

open Finset MAP.FirstCycle Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} {G : Network V F E} {A : Finset G.Block}
    [DecidableEq V] [DecidableEq F]

def pair (i : Inactive G A) : Sym2 (Point G A) := s(some (i,false),some (i,true))

omit [DecidableEq V] [DecidableEq F] in
theorem pair_loopless (i : Inactive G A) : ¬ (pair i).IsDiag := by
  simp [pair,Sym2.mk_isDiag_iff]

omit [DecidableEq V] [DecidableEq F] in
/-- At most two points have the same tag. -/
theorem tag_pair {p q z : Point G A} (hne : p ≠ q) (ht : tag G A p = tag G A q)
    (hz : tag G A z = tag G A p) : z = p ∨ z = q := by
  rcases p with _ | ⟨a,t⟩ <;> rcases q with _ | ⟨b,u⟩ <;>
    rcases z with _ | ⟨c,v⟩ <;> try contradiction
  have hab : a = b := Subtype.ext (Option.some.inj ht)
  have hca : c = a := Subtype.ext (Option.some.inj hz)
  subst b c
  cases t <;> cases u <;> cases v <;> simp_all

variable [Fintype F] {hm : G.FreeMatching} {o : Orientation G} {x y : V}
    {p q : Point G A} {j : F} {i : Inactive G A} {t : Bool}

theorem admits_block (h : Admits G A hm o ∅ x (some (i,t))) : G.blockOf hm x = i.val := by
  have he := h.1
  rw [tag_project] at he
  split at he
  · contradiction
  exact (Option.some.inj he).symm

theorem rigid_project (h : Admits G A hm o ∅ x p) (ht : tag G A p = some (.inl j)) :
    p = project G A hm o x := by
  refine h.2.resolve_right ?_
  rw [ht]
  exact notMem_empty _

theorem admits_unique (hp : p ≠ none) (hx : Admits G A hm o ∅ x p)
    (hy : Admits G A hm o ∅ y p) : x = y := by
  obtain _ | ⟨i,t⟩ := p
  · contradiction
  have hs := admits_block hx
  have ht := admits_block hy
  by_contra hn
  obtain ⟨f,hf⟩ := (G.same_block_iff hm hn).mp (hs.trans ht.symm)
  have he : tag G A (some (i,t)) = some (.inl f) :=
    congrArg some (hs.symm.trans ((G.blockOf_eq_pair hm).mpr (by rw [hf]; simp)))
  exact o.separates f x y hf
    (((project_some G A hm o).mp (rigid_project hx he).symm).2.trans
      ((project_some G A hm o).mp (rigid_project hy he).symm).2.symm)

variable [Fintype V] {T : Finset (Point G A)} {N : Finset (Sym2 (Point G A))}
    (hr : none ∉ T) (hclosed : ∀ p ∈ T, ∀ q, s(p,q) ∈ matching G A → q ∈ T)

def blocks (T : Finset (Point G A)) : Finset (Inactive G A) :=
  univ.filter fun i => some (i,false) ∈ T

include hclosed in
theorem mem_blocks (i : Inactive G A) (t : Bool) :
    i ∈ blocks T ↔ some (i,t) ∈ T := by
  simp only [blocks,mem_filter,mem_univ,true_and]
  cases t with
  | false => rfl
  | true =>
    exact ⟨fun h => hclosed _ h _ (pair_mem G A i),fun h => hclosed _ h _
      (by rw [Sym2.eq_swap]; exact pair_mem G A i)⟩

include hr hclosed in
theorem block_tag {b : G.Block} (hp : p ∈ T) (ht : tag G A p = some b) :
    b ∈ (blocks T).image Subtype.val := by
  obtain _ | ⟨i,t⟩ := p
  · contradiction
  exact mem_image.mpr ⟨i,(mem_blocks hclosed i t).mpr hp,Option.some.inj ht⟩

include hr hclosed in
theorem block_project :
    G.blockOf hm x ∈ (blocks T).image Subtype.val ↔ project G A hm o x ∈ T := by
  constructor
  · intro hx
    obtain ⟨i,hi,he⟩ := mem_image.mp hx
    rw [(project_some G A hm o).mpr (show G.blockOf hm x = i.val ∧ o.side x = o.side x
      from ⟨he.symm,rfl⟩)]
    exact (mem_blocks hclosed i _).mp hi
  · intro hp
    have hn : G.blockOf hm x ∉ A := fun h => hr ((project_none G A hm o).mpr h ▸ hp)
    exact block_tag hr hclosed hp (by rw [tag_project,ite_eq_right hn])

include hr hclosed in
theorem free_cover : Covers pair (blocks T) T := by
  constructor
  · intro i hi p hp
    rcases Sym2.mem_iff.mp hp with rfl | rfl <;> exact (mem_blocks hclosed i _).mp hi
  · rintro (_ | ⟨i,t⟩) hp
    · contradiction
    refine ⟨i,⟨(mem_blocks hclosed i t).mpr hp,?_⟩,?_⟩
    · cases t <;> simp [pair]
    · intro j hj
      rcases Sym2.mem_iff.mp hj.2 with he | he <;>
        exact (Prod.mk.inj (Option.some.inj he)).1.symm

theorem in_cycle (hcov : matchedFinset N = T) {a : Sym2 (Point G A)}
    (ha : a ∈ N) (hp : p ∈ a) : p ∈ T := by
  rw [← hcov]
  exact mem_filter.mpr ⟨mem_univ _,a,ha,hp⟩

variable [Fintype E] (hn : IsEdgeMatching (graph G A hm o ∅) N) (hcov : matchedFinset N = T)

include hn in
theorem new_loopless (a : ↥N) : ¬ a.val.IsDiag := by
  obtain ⟨⟨p,q⟩,ha⟩ := a
  have hadj : (graph G A hm o ∅).Adj p q := (graph G A hm o ∅).mem_edgeFinset.mp (hn.1 ha)
  exact Sym2.mk_isDiag_iff.not.mpr hadj.ne

include hn hcov in
theorem new_cover : Covers (fun a : ↥N => a.val) univ T := by
  constructor
  · exact fun a _ _ hp => in_cycle hcov a.property hp
  · intro p hp
    rw [← hcov] at hp
    obtain ⟨_,a,ha,hp⟩ := mem_filter.mp hp
    refine ⟨⟨a,ha⟩,⟨mem_univ _,hp⟩,?_⟩
    intro b hb
    exact Subtype.ext (Classical.byContradiction fun h =>
      hn.2 _ b.property _ ha h _ ⟨hb.2,hp⟩)

end MAP.Endpoint.Cycle
