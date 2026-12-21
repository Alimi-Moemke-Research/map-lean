/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.BlockPayment
public import MAP.ClassEar
public import MAP.Iteration
public import MAP.EarToMatching

/-!
# A pair of contacts for which every realized ear pays

The split matching test can return any alternating path for its prescribed
contact labels. We choose a pair with a stronger guarantee. Every realized
ear containing both labels visits both contact blocks, and connectivity
keeps it within their inactive component. Thus the same payment inequality
applies regardless of the path or its internal labels.
-/

@[expose] public section
open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

namespace MAP.Endpoint

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] (G : Network V F E) (A : Finset G.Block)
    (hm : G.FreeMatching) (D : Finset G.Block) (o : Orientation G) (S : Finset F)

/-- A contact used by a realization has its inactive endpoint among
the visited blocks. This only uses membership of the label in the ear. -/
theorem visited_contact (hD : D ⊆ univ \ A) (c : Contact G A hm D)
    {L : List (Inactive G A × Bool)} {es : List E}
    (hr : Realized G A hm o S none L es) (hc : c.val ∈ es) :
    block G A hm D c ∈ (L.map fun x => x.1.val).toFinset := by
  obtain ⟨x,hx,y,_,he⟩ := Cslib.Multigraph.mem_edgeCut.mp c.property
  have hb := (Contraction.mem_lift _).mp hx
  have hx' : x ∈ G.paid c.val := by rw [he]; exact Sym2.mem_mk_left ..
  rw [block_eq G A hm D c hb (Sym2.mem_map.mpr ⟨x,hx',rfl⟩)]
  exact (mem_union.mp (hr.internal_new _ hc x hx')).resolve_left (mem_sdiff.mp (hD hb)).2

omit [Fintype E] in
/-- An ear meeting an inactive component stays in it. -/
theorem visited_component
    (sep : ∀ b ∈ D, ∀ a ∈ (univ \ A) \ D, ¬ (G.blockGraph hm).Adj b a)
    {L : List (Inactive G A × Bool)} {es : List E}
    (hr : Realized G A hm o S none L es) {b : G.Block} (hb : b ∈ D)
    (hvisit : b ∈ (L.map fun x => x.1.val).toFinset) :
    (L.map fun x => x.1.val).toFinset ⊆ D := by
  let R := (L.map fun x => x.1.val).toFinset
  let X := univ.filter fun r : (R : Set G.Block) => r.val ∈ D
  have hall : X = univ := by
    refine Gallai.eq_univ_of_closed _ hr.visited_connected
      ⟨⟨b,hvisit⟩,mem_filter.mpr ⟨mem_univ _,hb⟩⟩ ?_
    intro u hu v huv
    have hv : v.val ∉ A := by
      obtain ⟨x,_,he⟩ := List.mem_map.mp (List.mem_toFinset.mp v.property)
      exact he ▸ x.1.property
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra hn
    exact sep u.val (mem_filter.mp hu).2 v.val
      (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hv⟩,hn⟩) huv
  intro v hv
  have hx : (⟨v,hv⟩ : (R : Set G.Block)) ∈ X := hall.symm ▸ mem_univ _
  exact (mem_filter.mp hx).2

variable [DecidableEq E]

/-- Retain the alternating path certificate at the point where the
contact partition selects its two labels. This is the witness needed
for the perfect matching test with those exact attachments. -/
theorem class_path_labels (hA : A.Nonempty) (hfull : G.Feasible univ)
    (hD : D ⊆ univ \ A)
    (sep : ∀ b ∈ D, ∀ a ∈ (univ \ A) \ D, ¬ (G.blockGraph hm).Adj b a)
    (conn : ((G.blockGraph hm).induce (D : Set G.Block)).Connected)
    (fc : IsFactorCritical (graph G A hm o S))
    (T : Finset (Contact G A hm D)) (ht : T.Nonempty) (hne : T ≠ univ) :
    ∃ a ∈ T, ∃ b ∉ T, ∃ (x : Point G A) (l : List (Point G A))
      (N : Finset (Sym2 (Point G A))), (x :: l).Nodup ∧ none ∉ x :: l ∧
        IsEdgeMatching (graph G A hm o S) N ∧
        AlternatingPairs (matching G A) N none (x :: l) ∧
        Link G A hm o S none x a.val ∧
        Link G A hm o S ((x :: l).getLast (List.cons_ne_nil _ _)) none b.val := by
  let admits (X : Contact G A hm D → Prop) (p : Point G A) :=
    ∃ c, X c ∧ Link G A hm o S none p c.val
  have meet (X : Contact G A hm D → Prop) (hx : ∃ c, X c) :
      ∃ p ∈ component G A D, (graph G A hm o S).Adj none p ∧ admits X p := by
    obtain ⟨c,hc⟩ := hx
    obtain ⟨p,hp,hl⟩ := link_of_contact_component G A hm D o S hD sep c
    exact ⟨p,(mem_component G A D).mpr ⟨_,block_mem G A hm D c,hp⟩,
      ⟨fun h => hl.1 (congrArg _ h),.inr ⟨_,hl⟩⟩,c,hc,hl⟩
  have cover : ∀ p ∈ component G A D, (graph G A hm o S).Adj none p →
      admits (fun c => c ∈ T) p ∨ admits (fun c => c ∉ T) p := by
    intro p hp h
    obtain ⟨b,hb,ht⟩ := (mem_component G A D).mp hp
    rcases h.2 with he | ⟨e,hl⟩
    · cases he.trans ht
    obtain ⟨c,hc,_⟩ := contact_of_link G A hm D o S hD hl ht hb
    rw [← hc] at hl
    by_cases hmem : c ∈ T
    · exact .inl ⟨c,hmem,hl⟩
    · exact .inr ⟨c,hmem,hl⟩
  have hclosed : ∀ u ∈ component G A D, ∀ v, (graph G A hm o S).Adj u v →
      v ≠ none → v ∈ component G A D :=
    fun u hu v hadj hv => by_contra (fun hn => hv (component_exit G A D hm o S sep hu hn hadj))
  have hr : ∃ c, c ∉ T := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  obtain ⟨x,l,N,⟨a,ha,hla⟩,⟨b,hb,hlb⟩,hsub,hnd,hN,hM⟩ :=
    class_path fc (connected G A hm o S hA hfull) (matching_ok G A hm o S)
      (matching_coverage G A) (root_notMem_component G A D)
      (component_connected G A D hm o S hD conn) hclosed
      (meet (fun c => c ∈ T) ht) (meet (fun c => c ∉ T) hr) cover
  exact ⟨a,ha,b,hb,x,l,N,hnd,
    fun h => root_notMem_component G A D (hsub (List.mem_toFinset.mpr h)),hN,hM,hla,hlb.symm⟩

end MAP.Endpoint

namespace MAP.Network

open MAP.Endpoint

variable {V F E U : Type} [Fintype V] [Fintype F] [Fintype E] [Fintype U]
    [DecidableEq V] [DecidableEq F] [DecidableEq E] [DecidableEq U]
    (G : Network V F E) {K : SimpleGraph U} [DecidableRel K.Adj] {π : U → G.Block}

/-- Some pair of distinct paid labels passes the split path test and
pays for every simple realization using those labels. This permits an
arbitrary choice of perfect matching when testing candidate pairs. -/
theorem paying_pair (hm : G.FreeMatching) (hfull : G.Feasible univ)
    (o : Orientation G) (S : Finset F) (hK : IsFactorCritical K)
    (hπ : Function.Surjective π)
    (hadj : ∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ (G.blockGraph hm).Adj (π a) (π b)))
    (A : Finset G.Block) (hA : A.Nonempty) (hne : A ≠ univ)
    (fc : IsFactorCritical (graph G A hm o S)) :
    ∃ e f : E, e ≠ f ∧
      (∃ (x : Point G A) (l : List (Point G A)) (N : Finset (Sym2 (Point G A))),
        (x :: l).Nodup ∧ none ∉ x :: l ∧ IsEdgeMatching (graph G A hm o S) N ∧
        AlternatingPairs (matching G A) N none (x :: l) ∧ Link G A hm o S none x e ∧
        Link G A hm o S ((x :: l).getLast (List.cons_ne_nil _ _)) none f) ∧
      ∀ (L : List (Inactive G A × Bool)) (es : List E),
        (L.map Prod.fst).Nodup → Realized G A hm o S none L es → e ∈ es → f ∈ es →
        remainingCost K π (A ∪ (L.map fun x => x.1.val).toFinset) + (L.length + 1) ≤
          remainingCost K π A := by
  obtain ⟨v,hv⟩ : ∃ v, v ∉ A := by
    by_contra! h
    exact hne (eq_univ_of_forall h)
  obtain ⟨D,_,hD,sep,conn⟩ := G.inactive_component hm hv
  obtain ⟨T,ht,ht',pay⟩ := block_payment G A hm D hπ hadj hD sep conn hK hfull hA
  obtain ⟨a,ha,b,hb,hpath⟩ :=
    class_path_labels G A hm D o S hA hfull hD sep conn fc T ht ht'
  refine ⟨a.val,b.val,fun h => hb ((Subtype.ext h : a = b) ▸ ha),hpath,?_⟩
  intro L es hn hr he hf
  have hleft := visited_contact G A hm D o S hD a hr he
  have hright := visited_contact G A hm D o S hD b hr hf
  have hsub := visited_component G A hm D o S sep hr (block_mem G A hm D a) hleft
  have gain := (hr.card_extension hn ∅).2
  have limit := card_le_univ (A ∪ (L.map fun x => x.1.val).toFinset)
  have length : L.length ≤ Fintype.card G.Block - A.card := by omega
  have drop := pay a ha b hb _ hsub hleft hright hr.visited_connected _ _ length
  unfold remainingCost
  rw [gain,← Nat.sub_sub]
  exact drop

end MAP.Network
