/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Realize
public import MAP.Repair

/-!
# Protection under extension by an alternating ear

Fix a cut avoiding all designated free labels and having at most one
crossing among the free and purchased labels. If it is constant on the
active blocks, every attachment at the root has the same side. We show
that a realized ear returning to the root cannot visit the other side.
-/

@[expose] public section
namespace MAP.Network

open Finset MAP.Endpoint Cslib.Multigraph Cslib.WeightedCut

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]

/-- Every deficient cut avoiding the designated labels is constant on
the vertices of the active blocks. -/
def GoodOn (G : Network V F E) (hm : G.FreeMatching) (A : Finset G.Block)
    (P : Finset E) (B : Finset F) : Prop :=
  ∀ T : Finset V, (edgeCut G.free T).card + (edgeCut G.paid T ∩ P).card < 2 →
    (∀ f ∈ B, f ∉ edgeCut G.free T) →
    ∀ x y, G.blockOf hm x ∈ A → G.blockOf hm y ∈ A → (x ∈ T ↔ y ∈ T)

private theorem side_of_noncut {I : Type} [Fintype I] {ends : I → Sym2 V}
    {T : Finset V} {e : I} {x y : V} (he : ends e = s(x,y)) (hn : e ∉ edgeCut ends T) :
    x ∈ T ↔ y ∈ T := by
  constructor
  · intro hx
    by_contra hy
    exact hn (mem_edgeCut.mpr ⟨x,hx,y,mem_compl.mpr hy,he⟩)
  · intro hy
    by_contra hx
    exact hn (mem_edgeCut.mpr ⟨y,hy,x,mem_compl.mpr hx,he.trans Sym2.eq_swap⟩)

variable {G : Network V F E} {hm : G.FreeMatching} {A : Finset G.Block}
    {P : Finset E} {S B : Finset F} {o : Orientation G} {T : Finset V}

omit [DecidableEq F] [Fintype E] [DecidableEq E] in
private theorem side_of_block {x y : V} {b : G.Block}
    (hx : G.blockOf hm x = b) (hy : G.blockOf hm y = b)
    (hs : ∀ f, b = .inl f → f ∉ edgeCut G.free T) : x ∈ T ↔ y ∈ T := by
  by_cases h : x = y
  · rw [h]
  obtain ⟨f,hf⟩ := (G.same_block_iff hm h).mp (hx.trans hy.symm)
  exact side_of_noncut hf (hs f (hx.symm.trans ((G.blockOf_eq_pair hm).mpr
    (by rw [hf]; exact Sym2.mem_mk_left ..))))

omit [DecidableEq F] in
/-- A root consisting of a genuine pair designates its own free label. -/
theorem goodOn_singleton (G : Network V F E) (hm : G.FreeMatching)
    (r : G.Block) (P : Finset E) (B : Finset F) (hr : ∀ f, r = .inl f → f ∈ B) :
    G.GoodOn hm {r} P B := by
  intro T _ hs x y hx hy
  exact side_of_block (mem_singleton.mp hx) (mem_singleton.mp hy) (fun f hf => hs f (hr f hf))

/-- Once all blocks are active, the invariant suffices for repair. -/
theorem protected_of_goodOn (h : G.GoodOn hm univ P B) : G.Protected P B := by
  intro T hT
  by_cases hc : 2 ≤ (edgeCut G.free T).card + (edgeCut G.paid T ∩ P).card
  · exact .inl hc
  right
  by_contra hb
  have ha := h T (lt_of_not_ge hc) (fun f hf hfc => hb ⟨f,hf,hfc⟩)
  obtain ⟨x,hx⟩ := hT.1
  exact hT.2 (eq_univ_of_forall (fun y => (ha x y (mem_univ _) (mem_univ _)).mp hx))

variable {p q : Point G A} {b : Inactive G A} {t : Bool} {x y : V}

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem admits_active (h : Admits G A hm o S x none) : G.blockOf hm x ∈ A := by
  have he := h.1
  by_contra hx
  rw [tag_project, ite_eq_right hx] at he
  contradiction

omit [Fintype V] [Fintype E] [DecidableEq E] in
private theorem admits_inactive (h : Admits G A hm o S x (some (b,t))) :
    G.blockOf hm x = b.val := by
  have he := h.1
  rw [tag_project] at he
  split at he
  · contradiction
  exact (Option.some.inj he).symm

/-- On a cut as above, all original incidences admitted at a point agree. -/
private def onSide (G : Network V F E) (A : Finset G.Block) (hm : G.FreeMatching)
    (o : Orientation G) (S : Finset F) (T : Finset V) (p : Point G A) : Prop :=
  ∃ x, Admits G A hm o S x p ∧ x ∈ T

variable (ha : ∀ x y, G.blockOf hm x ∈ A → G.blockOf hm y ∈ A → (x ∈ T ↔ y ∈ T))
    (hs : ∀ f ∈ S, f ∉ edgeCut G.free T)

omit [Fintype E] [DecidableEq E] in
include ha hs in
private theorem side_admits (hx : Admits G A hm o S x p) :
    onSide G A hm o S T p ↔ x ∈ T := by
  refine ⟨?_, fun h => ⟨x,hx,h⟩⟩
  rintro ⟨y,hy,hyT⟩
  cases p with
  | none => exact (ha y x (admits_active hy) (admits_active hx)).mp hyT
  | some z =>
    obtain ⟨b,t⟩ := z
    have hbx := admits_inactive hx
    have hby := admits_inactive hy
    by_cases hflex : flexible G S (tag G A (some (b,t)))
    · refine (side_of_block hby hbx ?_).mp hyT
      intro f hf
      change flexible G S (some b.val) at hflex
      rw [hf] at hflex
      exact hs f hflex
    have ht := ((project_some G A hm o).mp (hy.2.resolve_right hflex).symm).2.trans
      ((project_some G A hm o).mp (hx.2.resolve_right hflex).symm).2.symm
    obtain rfl | hne := eq_or_ne y x
    · exact hyT
    obtain ⟨f,hf⟩ := (G.same_block_iff hm hne).mp (hby.trans hbx.symm)
    exact (o.separates f y x hf ht).elim


variable {L : List (Inactive G A × Bool)} {es : List E} {e : E}

/-- Count only genuine free labels used along this suffix. -/
private def crossed (T : Finset V) (L : List (Inactive G A × Bool)) : Finset F :=
  (edgeCut G.free T).filter (fun f => (.inl f : G.Block) ∈ L.map (fun z => z.1.val))

private def crossings (T : Finset V) (L : List (Inactive G A × Bool)) (es : List E) : ℕ :=
  (crossed T L).card + (edgeCut G.paid T ∩ es.toFinset).card

private theorem crossings_le (T : Finset V) (L : List (Inactive G A × Bool))
    (es : List E) (P : Finset E) :
    crossings T L es ≤ (edgeCut G.free T).card + (edgeCut G.paid T ∩ (P ∪ es.toFinset)).card :=
  Nat.add_le_add (card_le_card (filter_subset _ _))
    (card_le_card (inter_subset_inter_left subset_union_right))

include ha hs in
private theorem paid_step (h : Link G A hm o S p q e) (hfresh : e ∉ es)
    (L : List (Inactive G A × Bool)) :
    crossings T L es ≤ crossings T L (e::es) ∧
      (crossings T L es = crossings T L (e::es) →
        (onSide G A hm o S T p ↔ onSide G A hm o S T q)) := by
  have hsub : edgeCut G.paid T ∩ es.toFinset ⊆ edgeCut G.paid T ∩ (e::es).toFinset :=
    inter_subset_inter_left (by rw [List.toFinset_cons]; exact subset_insert ..)
  refine ⟨Nat.add_le_add_left (card_le_card hsub) _, ?_⟩
  intro hc
  have heq := eq_of_subset_of_card_le hsub (Nat.add_left_cancel hc).symm.le
  obtain ⟨_,x,y,he,hx,hy⟩ := h
  rw [side_admits ha hs hx, side_admits ha hs hy]
  refine side_of_noncut he (fun heT => hfresh ?_)
  have he' : e ∈ edgeCut G.paid T ∩ (e::es).toFinset := mem_inter.mpr ⟨heT, by simp⟩
  rw [← heq] at he'
  exact List.mem_toFinset.mp (mem_inter.mp he').2

include ha hs in
private theorem free_step (h : Link G A hm o S p (some (b,t)) e)
    (r : Realized G A hm o S (some (b,!t)) L es) (hfresh : b ∉ L.map Prod.fst) :
    crossings T L es ≤ crossings T ((b,t)::L) es ∧
      (crossings T L es = crossings T ((b,t)::L) es →
        (onSide G A hm o S T (some (b,t)) ↔ onSide G A hm o S T (some (b,!t)))) := by
  have hsub : crossed T L ⊆ crossed T ((b,t)::L) := by
    intro f hf
    obtain ⟨hft,hfl⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨hft,List.mem_cons_of_mem _ hfl⟩
  refine ⟨Nat.add_le_add_right (card_le_card hsub) _, ?_⟩
  intro hc
  have heq := eq_of_subset_of_card_le hsub (Nat.add_right_cancel hc).symm.le
  obtain ⟨_,_,x,_,_,hx⟩ := h
  obtain ⟨y,hy⟩ : ∃ y, Admits G A hm o S y (some (b,!t)) := by
    cases r with
    | last h | step h _ => obtain ⟨_,y,_,_,hy,_⟩ := h; exact ⟨y,hy⟩
  rw [side_admits ha hs hx, side_admits ha hs hy]
  refine side_of_block (admits_inactive hx) (admits_inactive hy) ?_
  intro f hf hft
  have hm' : f ∈ crossed T ((b,t)::L) := mem_filter.mpr ⟨hft,List.mem_cons.mpr (.inl hf.symm)⟩
  rw [← heq] at hm'
  obtain ⟨z,hz,hzf⟩ := List.mem_map.mp (mem_filter.mp hm').2
  exact hfresh (List.mem_map.mpr ⟨z,hz,Subtype.ext (hzf.trans hf.symm)⟩)


include ha hs in
/-- If the suffix contains a crossing, we require its starting point
to be on the root side. Without a crossing the suffix itself forces
this, by propagation backwards from its last link. -/
private theorem realized_side (r : Realized G A hm o S p L es)
    (hn : es.Nodup) (hb : (L.map Prod.fst).Nodup) (hc : crossings T L es ≤ 1)
    (hp : crossings T L es = 0 ∨ (onSide G A hm o S T p ↔ onSide G A hm o S T none)) :
    (onSide G A hm o S T p ↔ onSide G A hm o S T none) ∧
    ∀ z ∈ L, ∀ s, (onSide G A hm o S T (some (z.1,s)) ↔ onSide G A hm o S T none) := by
  induction r with
  | @last p e h =>
    refine ⟨?_, by simp⟩
    rcases hp with hz | hp
    · obtain ⟨hle,heq⟩ := paid_step ha hs h (es := []) (by simp) []
      exact heq (by omega)
    exact hp
  | @step p b t e L es h r ih =>
    obtain ⟨hen,hn⟩ := List.nodup_cons.mp hn
    obtain ⟨hbn,hb⟩ := List.nodup_cons.mp hb
    obtain ⟨h₁,e₁⟩ := free_step ha hs h r hbn
    obtain ⟨h₂,e₂⟩ := paid_step ha hs h hen ((b,t)::L)
    have hstart : crossings T L es = 0 ∨
        (onSide G A hm o S T (some (b,!t)) ↔ onSide G A hm o S T none) := by
      by_cases hz : crossings T L es = 0
      · exact .inl hz
      exact .inr ((e₁ (by omega)).symm.trans ((e₂ (by omega)).symm.trans
        (hp.resolve_left (by omega))))
    obtain ⟨hexit,hrest⟩ := ih hn hb (h₁.trans (h₂.trans hc)) hstart
    have hentry : onSide G A hm o S T (some (b,t)) ↔ onSide G A hm o S T none := by
      by_cases he : crossings T L es = crossings T ((b,t)::L) es
      · exact (e₁ he).trans hexit
      exact (e₂ (by omega)).symm.trans (hp.resolve_left (by omega))
    constructor
    · exact hp.elim (fun hz => (e₂ (by omega)).trans hentry) id
    intro z hz s
    rcases List.mem_cons.mp hz with rfl | hz
    · have hbool : s = t ∨ s = !t := by cases s <;> cases t <;> simp
      rcases hbool with rfl | rfl
      · exact hentry
      · exact hexit
    exact hrest z hz s

/-- Adding an ear preserves protection. The attachment set may be any
subset of the designated labels. Each paid label and each inactive block
appears at most once in the ear. -/
theorem goodOn_realized (h : G.GoodOn hm A P B) (hSB : S ⊆ B)
    (r : Realized G A hm o S none L es) (hn : es.Nodup) (hb : (L.map Prod.fst).Nodup) :
    G.GoodOn hm (A ∪ (L.map (fun p => p.1.val)).toFinset) (P ∪ es.toFinset) B := by
  intro T hc hB
  have ha := h T (lt_of_le_of_lt (Nat.add_le_add_left
    (card_le_card (inter_subset_inter_left subset_union_left)) _) hc) hB
  have hs : ∀ f ∈ S, f ∉ edgeCut G.free T := fun f hf => hB f (hSB hf)
  have hc' : crossings T L es ≤ 1 := Nat.le_of_lt_succ ((crossings_le T L es P).trans_lt hc)
  have hL := (realized_side ha hs r hn hb hc' (.inr Iff.rfl)).2
  have hv (v : V) (hv : G.blockOf hm v ∈ A ∪ (L.map (fun z => z.1.val)).toFinset) :
      v ∈ T ↔ onSide G A hm o S T none := by
    have hproj : Admits G A hm o S v (project G A hm o v) := ⟨rfl,.inl rfl⟩
    rw [← side_admits ha hs hproj]
    rcases mem_union.mp hv with hv | hv
    · rw [(project_none G A hm o).mpr hv]
    obtain ⟨z,hz,hzv⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [(project_some G A hm o (b := z.1) (t := o.side v)).mpr ⟨hzv.symm,rfl⟩]
    exact hL z hz _
  exact fun x y hx hy => (hv x hx).trans (hv y hy).symm

end MAP.Network
