/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.LiftSpace

/-!
# Lifting one outside run in Lemma 5.1

Choose the two attachments independently. An odd run has a marked
attachment on at least one side. A new copy of the chosen inner endpoint
on that side gives an ear of odd length.
-/

@[expose] public section
namespace MAP.Lift

open Finset MAP.Matching
open Cslib.Combinatorics.HamiltonianAndGallai

variable {U W : Type} {K : SimpleGraph W} {marked : W → Prop}
    {H : SimpleGraph (Index U W)} {S : Finset (Index U W)}
    {a b : W} {L : List W}

private theorem reverse_chain {V : Type} {G : SimpleGraph V} {l : List V}
    (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ hxy => hxy.symm)

private theorem reverse_run (hp : (a :: (L ++ [b])).IsChain K.Adj) :
    (b :: (L.reverse ++ [a])).IsChain K.Adj := by
  simpa only [List.reverse_cons, List.reverse_append, List.reverse_singleton, List.cons_append,
    List.nil_append, List.reverse_nil] using reverse_chain hp

/-- Lift the left end of a nonempty run. When the endpoint is marked,
choose an inner vertex even if an old outer name is also available. -/
private theorem attach_run (sp : Space K marked H)
    (hi : ∀ u, inner u ∈ S) (ha : outer a ∈ S ∨ marked a)
    (hp : (a :: L).IsChain K.Adj) (hne : L ≠ [])
    (hu : ∀ w ∈ L, ¬ marked w) :
    ∃ x ∈ S, (marked a → ∃ u, x = inner u) ∧ (x :: L.map outer).IsChain H.Adj := by
  have hm : (L.map outer).IsChain H.Adj := by
    refine (List.isChain_map _).mpr ?_
    exact (List.isChain_cons.mp hp).2.imp_of_mem_imp
      (fun x y hx hy e => sp.outside x y (hu _ hx) (hu _ hy) e)
  cases L with
  | nil => exact (hne rfl).elim
  | cons w l =>
    have hadj := (List.isChain_cons_cons.mp hp).1
    have hw := hu w (by simp)
    by_cases h : marked a
    · obtain ⟨u,he⟩ := sp.attach a w h hw hadj
      exact ⟨inner u,hi u,fun _ => ⟨u,rfl⟩,List.isChain_cons_cons.mpr ⟨he,hm⟩⟩
    · exact ⟨outer a,ha.resolve_right h,fun hm => (h hm).elim,
        List.isChain_cons_cons.mpr ⟨sp.outside _ _ h hw hadj,hm⟩⟩

private theorem attach_both (sp : Space K marked H)
    (hi : ∀ u, inner u ∈ S) (ha : outer a ∈ S ∨ marked a) (hb : outer b ∈ S ∨ marked b)
    (hp : (a :: (L ++ [b])).IsChain K.Adj) (hne : L ≠ [])
    (hu : ∀ w ∈ L, ¬ marked w) :
    ∃ x ∈ S, ∃ y ∈ S, (marked a → ∃ u, x = inner u) ∧
      (x :: (L.map outer ++ [y])).IsChain H.Adj := by
  have left : ((a :: L) ++ [b]).IsChain K.Adj := hp
  have right : ((b :: L.reverse) ++ [a]).IsChain K.Adj := reverse_run hp
  obtain ⟨x,hx,hinner,hxL⟩ := attach_run sp hi ha left.left_of_append hne hu
  obtain ⟨y,hy,_,hyL⟩ := attach_run sp hi hb right.left_of_append
    (by simpa using hne) (fun w hw => hu w (List.mem_reverse.mp hw))
  have hyL' : (L.map outer ++ [y]).IsChain H.Adj := by
    simpa only [List.reverse_cons,List.map_reverse,List.reverse_reverse] using reverse_chain hyL
  have hleft : ([x] ++ L.map outer).IsChain H.Adj := hxL
  exact ⟨x,hx,y,hy,hinner,hleft.append_overlap hyL' (by simpa using hne)⟩

private theorem outer_nodup (hn : L.Nodup) : (L.map (outer (U := U))).Nodup :=
  hn.map (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))

variable [DecidableEq U] [DecidableEq W]

private theorem disjoint_outer (hf : ∀ w ∈ L, Fresh S w) :
    Disjoint S (L.map outer).toFinset := by
  refine disjoint_left.mpr ?_
  intro v hv h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  exact (hf w hw).1 hv

private theorem fresh_outside {w : W} (hn : w ∉ L) (hf : Fresh S w) :
    Fresh (S ∪ (L.map outer).toFinset) w := by
  refine ⟨?_, fun u => ?_⟩
  · rw [mem_union]
    rintro (hs | hl)
    · exact hf.1 hs
    · obtain ⟨x, hx, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
      exact hn (Sum.inl.inj (Sum.inr.inj he) ▸ hx)
  · rw [mem_union]
    rintro (hs | hl)
    · exact hf.2 u hs
    · obtain ⟨x, _, he⟩ := List.mem_map.mp (List.mem_toFinset.mp hl)
      cases he

private theorem fresh_pad {w z : W} (u : U) (hne : w ≠ z) (hf : Fresh S w) :
    Fresh (insert (pad u z) S) w := by
  refine ⟨fun h => ?_, fun v h => ?_⟩
  · rcases mem_insert.mp h with he | hs
    · cases he
    · exact hf.1 hs
  · rcases mem_insert.mp h with he | hs
    · exact hne (congrArg Prod.snd (Sum.inr.inj (Sum.inr.inj he)))
    · exact hf.2 v hs

variable [Fintype U] [Fintype W] [DecidableRel H.Adj]

/-- Add one pad on the left when the run has odd order. -/
private theorem lift_left (sp : Space K marked H)
    (hS : IsFactorCritical (H.induce (S : Set (Index U W))))
    (hi : ∀ u, inner u ∈ S) (ha : marked a) (hb : outer b ∈ S ∨ marked b)
    (hp : (a :: (L ++ [b])).IsChain K.Adj) (ho : ¬ Even L.length)
    (hu : ∀ w ∈ L, ¬ marked w) (hf : ∀ w ∈ L, Fresh S w) (hn : L.Nodup) :
    ∃ u, ∃ w ∈ L, IsFactorCritical
      (H.induce (↑(insert (pad u w) (S ∪ (L.map outer).toFinset)) : Set (Index U W))) := by
  have hne : L ≠ [] := by rintro rfl; simp at ho
  obtain ⟨x,hx,y,hy,hin,hpath⟩ := attach_both sp hi (.inr ha) hb hp hne hu
  obtain ⟨u,rfl⟩ := hin ha
  have hw := List.head_mem hne
  let w := L.head hne
  have hpL : pad u w ∉ L.map outer := by
    intro h
    obtain ⟨z,_,he⟩ := List.mem_map.mp h
    cases he
  obtain ⟨path,hd,hnd,he⟩ := pad_odd_run hpath (by simpa using ho) (disjoint_outer hf)
    (outer_nodup hn) ((hf w hw).2 u) hpL (sp.twins u w) (by
      intro v hv
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
      exact sp.same u w z)
  have hc := factorCritical_add_odd_ear (L := pad u w :: L.map outer) hS hx hy path hd hnd he
  rw [List.toFinset_cons, union_insert] at hc
  exact ⟨u, w, hw, hc⟩

private theorem lift_odd (sp : Space K marked H)
    (hS : IsFactorCritical (H.induce (S : Set (Index U W))))
    (hi : ∀ u, inner u ∈ S) (ha : outer a ∈ S ∨ marked a) (hb : outer b ∈ S ∨ marked b)
    (hp : (a :: (L ++ [b])).IsChain K.Adj) (ho : ¬ Even L.length)
    (hm : marked a ∨ marked b)
    (hu : ∀ w ∈ L, ¬ marked w) (hf : ∀ w ∈ L, Fresh S w) (hn : L.Nodup) :
    ∃ u, ∃ w ∈ L, IsFactorCritical
      (H.induce (↑(insert (pad u w) (S ∪ (L.map outer).toFinset)) : Set (Index U W))) := by
  rcases hm with hm | hm
  · exact lift_left sp hS hi hm hb hp ho hu hf hn
  · obtain ⟨u,w,hw,hc⟩ := lift_left sp hS hi hm ha (reverse_run hp) (by simpa using ho)
      (fun z hz => hu z (List.mem_reverse.mp hz)) (fun z hz => hf z (List.mem_reverse.mp hz))
      (List.nodup_reverse.mpr hn)
    rw [List.map_reverse, List.toFinset_reverse] at hc
    exact ⟨u,w,List.mem_reverse.mp hw,hc⟩

/-- Lift a single outside run. No copy is used for even runs, including
the empty run. For odd runs exactly one fresh padding name is used. -/
theorem lift_run (sp : Space K marked H)
    (hS : IsFactorCritical (H.induce (S : Set (Index U W))))
    (hi : ∀ u, inner u ∈ S) (ha : outer a ∈ S ∨ marked a) (hb : outer b ∈ S ∨ marked b)
    (hp : (a :: (L ++ [b])).IsChain K.Adj) (ho : ¬ Even L.length → marked a ∨ marked b)
    (hu : ∀ w ∈ L, ¬ marked w) (hf : ∀ w ∈ L, Fresh S w) (hn : L.Nodup) :
    ∃ T : Finset (Index U W), IsFactorCritical (H.induce (T : Set (Index U W))) ∧
      S ⊆ T ∧ (∀ w ∈ L, outer w ∈ T) ∧ (∀ w ∉ L, Fresh S w → Fresh T w) ∧
      T.card ≤ S.card + L.length + L.length % 2 := by
  by_cases hne : L = []
  · subst L
    exact ⟨S, hS, Subset.rfl, by simp, fun _ _ ht => ht, by simp⟩
  let T := S ∪ (L.map outer).toFinset
  have hm (w) (hw : w ∈ L) : outer w ∈ T :=
    mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w,hw,rfl⟩))
  have hs : T.card ≤ S.card + L.length := by
    have hl := List.toFinset_card_le (l := L.map (outer (U := U)))
    rw [List.length_map] at hl
    exact (card_union_le _ _).trans (Nat.add_le_add_left hl _)
  by_cases he : Even L.length
  · obtain ⟨x,hx,y,hy,_,hpath⟩ := attach_both sp hi ha hb hp hne hu
    have hc := factorCritical_add_odd_ear hS hx hy hpath (disjoint_outer hf)
      (outer_nodup hn) (by simpa using he)
    exact ⟨T, hc, subset_union_left, hm, fun _ hw h => fresh_outside hw h, by omega⟩
  · obtain ⟨u,z,hz,hc⟩ := lift_odd sp hS hi ha hb hp he (ho he) hu hf hn
    refine ⟨insert (pad u z) T, hc, subset_union_left.trans (subset_insert _ _),
      fun w hw => mem_insert_of_mem (hm w hw), ?_, ?_⟩
    · intro w hw h
      exact fresh_pad u (fun e => hw (e.symm ▸ hz)) (fresh_outside hw h)
    · have hsize := card_insert_le (pad u z) T
      rw [Nat.even_iff] at he
      omega

end MAP.Lift
