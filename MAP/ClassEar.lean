/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.ClassPath
public import MAP.ContactBlock
public import MAP.ContractEndpoint
public import MAP.EndpointComponent
public import MAP.Realize

/-!
# Ears crossing a prescribed partition of the contacts

The two classes consist of original labels. An endpoint may admit labels
from both classes. After splitting the root, we retain the two selected
contact labels when realizing the alternating path.
-/

@[expose] public section
namespace MAP.Endpoint

open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai

variable {V F E : Type} (G : Network V F E) (A : Finset G.Block)
    [DecidableEq V] [DecidableEq F] [Fintype F] (hm : G.FreeMatching)
    (D : Finset G.Block) (o : Orientation G) (S : Finset F)
    [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
theorem Link.symm {G : Network V F E} {A : Finset G.Block} {hm : G.FreeMatching}
    {o : Orientation G} {S : Finset F} {p q : Point G A} {e : E} (h : Link G A hm o S p q e) :
    Link G A hm o S q p e := by
  obtain ⟨hne,x,y,he,hx,hy⟩ := h
  exact ⟨hne.symm,y,x,he.trans Sym2.eq_swap,hy,hx⟩

omit [Fintype V] [Fintype E] [Fintype F] in
private theorem mem_visited_iff {G : Network V F E} {A : Finset G.Block} {p : Point G A} {b : G.Block}
    {L : List (Inactive G A × Bool)} (ht : tag G A p = some b) :
    p ∈ pairPath G A L ↔ b ∈ (L.map fun x => x.1.val).toFinset := by
  rcases p with _ | ⟨c,t⟩
  · cases ht
  obtain rfl := Option.some.inj ht
  rw [mem_pairPath,List.mem_toFinset,List.mem_map,List.mem_map]
  exact ⟨fun ⟨x,hx,he⟩ => ⟨x,hx,congrArg Subtype.val he⟩,
    fun ⟨x,hx,he⟩ => ⟨x,hx,Subtype.ext he⟩⟩

omit [Fintype E] in
private theorem visited_subset {L : List (Inactive G A × Bool)}
    (hsub : (pairPath G A L).toFinset ⊆ component G A D) :
    (L.map fun x => x.1.val).toFinset ⊆ D := by
  intro b hb
  obtain ⟨⟨c,t⟩,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
  have hp : some (c,t) ∈ pairPath G A L :=
    mem_pairPath.mpr (List.mem_map.mpr ⟨(c,t),hc,rfl⟩)
  exact (some_mem_component G A D).mp (hsub (List.mem_toFinset.mpr hp))

private def inClass (I : Contact G A hm D → Prop) (p : Point G A) : Prop :=
  ∃ c, I c ∧ tag G A p = some (block G A hm D c) ∧ Link G A hm o S none p c.val

private theorem meets_class (hD : D ⊆ univ \ A)
    (sep : ∀ b ∈ D, ∀ a ∈ (univ \ A) \ D, ¬ (G.blockGraph hm).Adj b a)
    {I : Contact G A hm D → Prop} (hi : ∃ c, I c) :
    ∃ p ∈ component G A D, (graph G A hm o S).Adj none p ∧ inClass G A hm D o S I p := by
  obtain ⟨c,hc⟩ := hi
  obtain ⟨p,ht,hl⟩ := link_of_contact_component G A hm D o S hD sep c
  have hp := (mem_component G A D).mpr ⟨_,block_mem G A hm D c,ht⟩
  exact ⟨p,hp,⟨fun h => hl.1 (congrArg _ h),.inr ⟨_,hl⟩⟩,c,hc,ht,hl⟩

private theorem covers_classes (hD : D ⊆ univ \ A) (I : Contact G A hm D → Prop) :
    ∀ p ∈ component G A D, (graph G A hm o S).Adj none p →
      inClass G A hm D o S I p ∨ inClass G A hm D o S (fun c => ¬ I c) p := by
  intro p hp h
  obtain ⟨b,hb,ht⟩ := (mem_component G A D).mp hp
  rcases h.2 with he | ⟨e,hl⟩
  · cases he.trans ht
  obtain ⟨c,hc,hb'⟩ := contact_of_link G A hm D o S hD hl ht hb
  have htag := ht.trans (congrArg some hb'.symm)
  rw [← hc] at hl
  by_cases hi : I c
  · exact .inl ⟨c,hi,htag,hl⟩
  · exact .inr ⟨c,hi,htag,hl⟩

variable [DecidableEq E]

/-- Lemma 4.3 with the two purchased contacts specified at the ends. -/
theorem class_ear_labels (hA : A.Nonempty) (hfull : G.Feasible univ)
    (hD : D ⊆ univ \ A)
    (sep : ∀ b ∈ D, ∀ a ∈ (univ \ A) \ D, ¬ (G.blockGraph hm).Adj b a)
    (conn : ((G.blockGraph hm).induce (D : Set G.Block)).Connected)
    (fc : IsFactorCritical (graph G A hm o S))
    (T : Finset (Contact G A hm D)) (ht : T.Nonempty) (hne : T ≠ univ) :
    ∃ a ∈ T, ∃ b ∉ T, ∃ (L : List (Inactive G A × Bool)) (es : List E),
      (L.map Prod.fst).Nodup ∧ Realized G A hm o S none L (a.val :: (es ++ [b.val])) ∧
      (a.val :: (es ++ [b.val])).Nodup ∧ (L.map fun x => x.1.val).toFinset ⊆ D ∧
      block G A hm D a ∈ (L.map fun x => x.1.val).toFinset ∧
      block G A hm D b ∈ (L.map fun x => x.1.val).toFinset := by
  have hclosed : ∀ u ∈ component G A D, ∀ v, (graph G A hm o S).Adj u v →
      v ≠ none → v ∈ component G A D := by
    intro u hu v hadj hv
    exact by_contra (fun hn => hv (component_exit G A D hm o S sep hu hn hadj))
  have hr : ∃ c, c ∉ T := by
    by_contra h
    exact hne (eq_univ_of_forall (fun c => by_contra (fun hc => h ⟨c,hc⟩)))
  obtain ⟨x,l,N,⟨a,ha,hta,hla⟩,⟨b,hb,htb,hlb⟩,hsub,hnd,hN,hM⟩ :=
    class_path fc (connected G A hm o S hA hfull) (matching_ok G A hm o S)
      (matching_coverage G A) (root_notMem_component G A D)
      (component_connected G A D hm o S hD conn) hclosed
      (meets_class G A hm D o S hD sep (I := fun c => c ∈ T) ht)
      (meets_class G A hm D o S hD sep hr)
      (covers_classes G A hm D o S hD (fun c => c ∈ T))
  have hab : a.val ≠ b.val := fun h => hb ((Subtype.ext h : a = b) ▸ ha)
  obtain ⟨L,es,hL,_,hblocks,hreal,hes⟩ :=
    realize_path hM hN hnd (List.cons_ne_nil x l) hla hlb.symm hab
  refine ⟨a,ha,b,hb,L,es,hblocks,hreal,hes,visited_subset G A D ?_,
    (mem_visited_iff hta).mp ?_,(mem_visited_iff htb).mp ?_⟩
  · rwa [← hL]
  · rw [← hL]
    exact List.mem_cons_self
  · rw [← hL]
    exact List.getLast_mem _

/-- An ear meeting both classes visits only blocks of the chosen component. -/
theorem class_ear (hA : A.Nonempty) (hfull : G.Feasible univ)
    (hD : D ⊆ univ \ A)
    (sep : ∀ b ∈ D, ∀ a ∈ (univ \ A) \ D, ¬ (G.blockGraph hm).Adj b a)
    (conn : ((G.blockGraph hm).induce (D : Set G.Block)).Connected)
    (fc : IsFactorCritical (graph G A hm o S))
    (T : Finset (Contact G A hm D)) (ht : T.Nonempty) (hne : T ≠ univ) :
    ∃ a ∈ T, ∃ b ∉ T, ∃ (L : List (Inactive G A × Bool)) (es : List E),
      (L.map Prod.fst).Nodup ∧ Realized G A hm o S none L es ∧ es.Nodup ∧
      (L.map fun x => x.1.val).toFinset ⊆ D ∧
      block G A hm D a ∈ (L.map fun x => x.1.val).toFinset ∧
      block G A hm D b ∈ (L.map fun x => x.1.val).toFinset := by
  obtain ⟨a,ha,b,hb,L,es,h⟩ := class_ear_labels G A hm D o S hA hfull hD sep conn fc T ht hne
  exact ⟨a,ha,b,hb,L,a.val :: (es ++ [b.val]),h⟩

end MAP.Endpoint
