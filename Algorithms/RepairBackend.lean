/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Input
public import MAP.Repair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Repairing a designated free edge on encoded inputs

Delete the designated free row, keep all other free rows and the paid
rows already purchased, and compute the component of the first endpoint.
If the second endpoint lies outside this component, buy the first paid
row crossing it. The row keys distinguish parallel edges.
-/

@[expose] public section

open Finset Cslib.Multigraph Cslib.WeightedCut

namespace MAP.Network

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]
    (G : Network V F E) {P Q : Finset E} {B : Finset F} {f : F}
    {J : SimpleGraph V} {x y : V}
    (hxy : G.free f = s(x,y))
    (hadj : ∀ u v, J.Adj u v ↔ (∃ g ≠ f, G.free g = s(u,v)) ∨
      ∃ e ∈ P, G.paid e = s(u,v))

include hxy hadj in
/-- Removing the designated free edge leaves at most two components.
Otherwise their complement is an unprotected cut with no crossing. -/
private theorem reach_endpoint (h : G.Protected P (insert f B)) (z : V) :
    J.Reachable x z ∨ J.Reachable y z := by
  classical
  let R := univ.filter (fun v => J.Reachable x v ∨ J.Reachable y v)
  have hx : x ∈ R := mem_filter.mpr ⟨mem_univ _,.inl .rfl⟩
  have hy : y ∈ R := mem_filter.mpr ⟨mem_univ _,.inr .rfl⟩
  have closed {u v} (hu : u ∈ R) (huv : J.Adj u v) : v ∈ R :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.imp
      (fun hr => hr.trans huv.reachable) (fun hr => hr.trans huv.reachable)⟩
  have hf : edgeCut G.free R = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun g hg => ?_
    obtain ⟨u,hu,v,hv,he⟩ := mem_edgeCut.mp hg
    apply mem_compl.mp hv
    by_cases hgf : g = f
    · subst g
      rcases Sym2.eq_iff.mp (he.symm.trans hxy) with h | h
      · exact h.2.symm ▸ hy
      · exact h.2.symm ▸ hx
    · exact closed hu ((hadj u v).mpr (.inl ⟨g,hgf,he⟩))
  have hp : edgeCut G.paid R ∩ P = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
    obtain ⟨hc,he⟩ := mem_inter.mp he
    obtain ⟨u,hu,v,hv,hv'⟩ := mem_edgeCut.mp hc
    exact (mem_compl.mp hv) (closed hu ((hadj u v).mpr (.inr ⟨e,he,hv'⟩)))
  have hall : R = univ := by
    by_contra hn
    have hh := h R ⟨⟨x,hx⟩,hn⟩
    simp [hf,hp] at hh
  exact (mem_filter.mp (show z ∈ R by rw [hall]; exact mem_univ _)).2

include hxy hadj in
/-- A replacement crossing the component of the first endpoint repairs
every deficient cut formerly separated by the designated edge. -/
theorem repair_component (R : Finset V) (hr : ∀ v, v ∈ R ↔ J.Reachable x v)
    (hfull : G.Feasible univ) (h : G.Protected P (insert f B))
    (hsub : P ⊆ Q)
    (hbuy : y ∉ R → (edgeCut G.paid R).Nonempty → (edgeCut G.paid R ∩ Q).Nonempty) :
    G.Protected Q B := by
  intro T hT
  by_cases ok : 2 ≤ (edgeCut G.free T).card + (edgeCut G.paid T ∩ P).card
  · exact .inl (ok.trans (Nat.add_le_add_left
      (card_le_card (inter_subset_inter_left hsub)) _))
  obtain ⟨g,hg,hgt⟩ := (h T hT).resolve_left ok
  rcases mem_insert.mp hg with hgf | hg
  case inr => exact .inr ⟨g,hg,hgt⟩
  subst g
  left
  have hc := card_pos.mpr (show (edgeCut G.free T).Nonempty from ⟨_,hgt⟩)
  have hc1 : (edgeCut G.free T).card = 1 := by omega
  have hc0 : (edgeCut G.paid T ∩ P).card = 0 := by omega
  have hfree : edgeCut G.free T = {f} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hgt) (by rw [hc1,card_singleton])).symm
  have propagate (u v : V) (had : J.Adj u v) (hu : u ∈ T) : v ∈ T := by
    by_contra hv
    rcases (hadj u v).mp had with ⟨k,hk,hk'⟩ | ⟨e,he,he'⟩
    · have hkt := mem_edgeCut.mpr ⟨u,hu,v,mem_compl.mpr hv,hk'⟩
      rw [hfree] at hkt
      exact hk (mem_singleton.mp hkt)
    · have het : e ∈ edgeCut G.paid T ∩ P :=
        mem_inter.mpr ⟨mem_edgeCut.mpr ⟨u,hu,v,mem_compl.mpr hv,he'⟩,he⟩
      exact notMem_empty e ((card_eq_zero.mp hc0) ▸ het)
  have side {u v} (h : J.Reachable u v) : u ∈ T ↔ v ∈ T := by
    obtain ⟨w⟩ := h
    induction w with
    | nil => exact Iff.rfl
    | cons had _ ih =>
      exact Iff.trans ⟨propagate _ _ had,propagate _ _ had.symm⟩ ih
  have hdiff : ¬ (x ∈ T ↔ y ∈ T) := by
    obtain ⟨u,hu,v,hv,he⟩ := mem_edgeCut.mp hgt
    rcases Sym2.eq_iff.mp (he.symm.trans hxy) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact fun h => (mem_compl.mp hv) (h.mp hu)
    · exact fun h => (mem_compl.mp hv) (h.mpr hu)
  have hy : y ∉ R := fun hy => hdiff (side ((hr y).mp hy))
  have hx : x ∈ R := (hr x).mpr .rfl
  have hrf : edgeCut G.free R ⊆ {f} := by
    intro k hk
    obtain ⟨u,hu,v,hv,he⟩ := mem_edgeCut.mp hk
    apply mem_singleton.mpr
    by_contra hne
    exact (mem_compl.mp hv) ((hr v).mpr (((hr u).mp hu).trans
      ((hadj u v).mpr (.inl ⟨k,hne,he⟩)).reachable))
  have hcap := hfull R ⟨⟨x,hx⟩,fun h => hy (h ▸ mem_univ y)⟩
  rw [inter_univ] at hcap
  have hle := card_le_card hrf
  rw [card_singleton] at hle
  obtain ⟨e,he⟩ := hbuy hy (card_pos.mp (by omega))
  obtain ⟨he,hq⟩ := mem_inter.mp he
  obtain ⟨u,hu,v,hv,he⟩ := mem_edgeCut.mp he
  have hxu := side ((hr u).mp hu)
  have hyv := side ((G.reach_endpoint hxy hadj h v).resolve_left
    (fun h => (mem_compl.mp hv) ((hr v).mpr h)))
  have het : e ∈ edgeCut G.paid T := by
    by_cases ht : u ∈ T
    · exact mem_edgeCut.mpr ⟨u,ht,v,mem_compl.mpr (fun hv =>
        hdiff (iff_of_true (hxu.mpr ht) (hyv.mpr hv))),he⟩
    · have hv' : v ∈ T := by
        by_contra h
        exact hdiff (iff_of_false (mt hxu.mp ht) (mt hyv.mp h))
      exact mem_edgeCut.mpr ⟨v,hv',u,mem_compl.mpr ht,he.trans Sym2.eq_swap⟩
  have hpos := card_pos.mpr (show (edgeCut G.paid T ∩ Q).Nonempty from
    ⟨e,mem_inter.mpr ⟨het,hq⟩⟩)
  omega

end MAP.Network

namespace MAP.Backend

open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (I : Input) (xs : List ℕ) (f : Row)

/-- Original vertex declarations and exactly the surviving edge rows. -/
def repairGraph : Cslib.Complexity.Graph :=
  ⟨I.1, ((I.2.1.filter fun g => decide (g.1 ≠ f.1)) ++
    (I.2.2.filter fun e => decide (e.1 ∈ xs))).map Prod.snd⟩

def repairShore : List ℕ := componentFrom (repairGraph I xs f) I.1 f.2.1

/-- All eligible replacements in input order. -/
def repairCandidates (t : Table) (shore : List ℕ) (v : ℕ) : List ℕ :=
  (t.filter fun e => decide (v ∉ shore ∧
    ((e.2.1 ∈ shore ∧ e.2.2 ∉ shore) ∨ (e.2.2 ∈ shore ∧ e.2.1 ∉ shore)))).map Prod.fst

/-- In a valid call the new key, if any, has not yet been purchased. -/
def repairStep : List ℕ :=
  (repairCandidates I.2.2 (repairShore I xs f) f.2.2).take 1 ++ xs

abbrev encRepair := encProd (encProd encInput encNames) encRow

@[fun_prop] theorem repairGraph_polytime :
    ComputableInPolyTime (fun p : (Input × List ℕ) × Row =>
      repairGraph p.1.1 p.1.2 p.2) encRepair encGraph := by
  unfold repairGraph
  fun_prop

@[fun_prop] theorem repairShore_polytime :
    ComputableInPolyTime (fun p : (Input × List ℕ) × Row =>
      repairShore p.1.1 p.1.2 p.2) encRepair encNames := by
  exact componentFrom_polytime.comp
    (g := fun p : (Input × List ℕ) × Row => ((repairGraph p.1.1 p.1.2 p.2,p.1.1.1),p.2.2.1))
    (by fun_prop)

@[fun_prop] theorem repairCandidates_polytime :
    ComputableInPolyTime (fun p : (Table × List ℕ) × ℕ =>
      repairCandidates p.1.1 p.1.2 p.2) (encProd (encProd encTable encNames) encNat) encNames := by
  unfold repairCandidates
  fun_prop

@[fun_prop] theorem repairStep_polytime :
    ComputableInPolyTime (fun p : (Input × List ℕ) × Row =>
      repairStep p.1.1 p.1.2 p.2) encRepair encNames := by
  have hs : ComputableInPolyTime (fun p : (Input × List ℕ) × Row =>
      repairCandidates p.1.1.2.2 (repairShore p.1.1 p.1.2 p.2) p.2.2.2)
      encRepair (encList encNat) :=
    repairCandidates_polytime.comp
      (g := fun p : (Input × List ℕ) × Row =>
        ((p.1.1.2.2,repairShore p.1.1 p.1.2 p.2),p.2.2.2))
      (((ComputableInPolyTime.prod (by fun_prop) repairShore_polytime)).prod (by fun_prop))
  have ht := ComputableInPolyTime.listTakeWithInput (count := fun _ => 1) hs (by fun_prop)
  have hx : ComputableInPolyTime (fun p : (Input × List ℕ) × Row => p.1.2)
      encRepair (encList encNat) := by fun_prop
  exact (ComputableInPolyTime.listAppend encNat).comp (ht.prod hx)

/-- On the full vertex list the computed component is exactly the set
of vertices reachable from the seed. -/
theorem componentFrom_reachable (H : Cslib.Complexity.Graph)
    (u v : {i // i ∈ H.vertices}) :
    v.val ∈ componentFrom H H.vertices u.val ↔ H.induced.Reachable u v := by
  let U := decodeNames H H.vertices
  have hall (x : {i // i ∈ H.vertices}) : x ∈ U := (mem_decodeNames _ _).mpr x.property
  let j : H.induced →g H.induced.induce (U : Set {i // i ∈ H.vertices}) :=
    { toFun := fun x => ⟨x,hall x⟩, map_rel' := fun h => h }
  let k : H.induced.induce (U : Set {i // i ∈ H.vertices}) →g H.induced :=
    { toFun := Subtype.val, map_rel' := fun h => h }
  rw [← mem_decodeNames H _ (u := v),componentFrom_spec H H.vertices u (hall u),
    mem_iterInducedNbh_iff_reachable H.induced U (hall u) (hall v)]
  exact ⟨fun h => h.map k, fun h => h.map j⟩

private theorem table_adj {vs : List ℕ} {t : Table} (h : ValidTable vs t)
    (p : Row → Bool) (u v : {i // i ∈ vs}) :
    ((u.val,v.val) ∈ (t.filter p).map Prod.snd ∨ (v.val,u.val) ∈ (t.filter p).map Prod.snd) ↔
      ∃ e : Entry t, p e.val = true ∧ endpoints h e = s(u,v) := by
  simp only [List.mem_map,List.mem_filter,Prod.ext_iff,endpoints,Sym2.eq_iff,Subtype.ext_iff]
  constructor
  · rintro (⟨e,⟨he,hp⟩,hu,hv⟩ | ⟨e,⟨he,hp⟩,hv,hu⟩)
    · exact ⟨⟨e,he⟩,hp,.inl ⟨hu,hv⟩⟩
    · exact ⟨⟨e,he⟩,hp,.inr ⟨hv,hu⟩⟩
  · rintro ⟨e,hp,⟨hu,hv⟩ | ⟨hv,hu⟩⟩
    · exact .inl ⟨e.val,⟨e.property,hp⟩,hu,hv⟩
    · exact .inr ⟨e.val,⟨e.property,hp⟩,hv,hu⟩

/-- Adjacency after removal uses another free label or a selected paid label. -/
theorem repairGraph_adj (h : Valid I) (f : Entry I.2.1) (u v : Vtx I) :
    (repairGraph I xs f.val).induced.Adj u v ↔
      (∃ g ≠ f, (network I h).free g = s(u,v)) ∨
      ∃ e ∈ selection I.2.2 xs, (network I h).paid e = s(u,v) := by
  change (repairGraph I xs f.val).toSimpleGraph.Adj u.val v.val ↔ _
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [repairGraph,List.map_append,List.mem_append]
  rw [or_or_or_comm,table_adj h.1,table_adj h.2]
  simp only [decide_eq_true_eq, mem_selection, network]
  have hk (g : Entry I.2.1) : g.val.1 ≠ f.val.1 ↔ g ≠ f :=
    (key_injective h.1).ne_iff
  simp_rw [hk]
  refine and_iff_right_of_imp ?_
  rintro (⟨g,_,hg⟩ | ⟨e,_,he⟩) heq
  · exact endpoints_loopless h.1 g (by rw [hg,Sym2.mk_isDiag_iff]; exact Subtype.ext heq)
  · exact endpoints_loopless h.2 e (by rw [he,Sym2.mk_isDiag_iff]; exact Subtype.ext heq)

/-- A paid row crosses the shore exactly when one of its two names is in it. -/
private theorem mem_paid_shore (h : Valid I) (shore : List ℕ) (e : Entry I.2.2) :
    e ∈ edgeCut (network I h).paid (univ.filter fun v : Vtx I => v.val ∈ shore) ↔
      ((e.val.2.1 ∈ shore ∧ e.val.2.2 ∉ shore) ∨ (e.val.2.2 ∈ shore ∧ e.val.2.1 ∉ shore)) := by
  let a : Vtx I := ⟨e.val.2.1,(h.2.2 _ e.property).1⟩
  let b : Vtx I := ⟨e.val.2.2,(h.2.2 _ e.property).2.1⟩
  have he : (network I h).paid e = s(a,b) := rfl
  simp only [mem_edgeCut,he,Sym2.eq_iff,mem_compl,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨u,hu,v,hv,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact .inl ⟨hu,hv⟩
    · exact .inr ⟨hu,hv⟩
  · rintro (⟨ha,hb⟩ | ⟨hb,ha⟩)
    · exact ⟨a,ha,b,hb,.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b,hb,a,ha,.inr ⟨rfl,rfl⟩⟩

theorem mem_repairCandidates (h : Valid I) (shore : List ℕ) (y k : ℕ) :
    k ∈ repairCandidates I.2.2 shore y ↔
      y ∉ shore ∧ ∃ e ∈ edgeCut (network I h).paid
        (univ.filter fun v : Vtx I => v.val ∈ shore), e.val.1 = k := by
  simp only [repairCandidates,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨e,⟨he,hy,hc⟩,hk⟩
    exact ⟨hy,⟨e,he⟩,(mem_paid_shore I h shore _).mpr hc,hk⟩
  · rintro ⟨hy,e,hc,hk⟩
    exact ⟨e.val,⟨e.property,hy,(mem_paid_shore I h shore e).mp hc⟩,hk⟩

theorem selection_repairStep :
    selection I.2.2 xs ⊆ selection I.2.2 (repairStep I xs f) := by
  intro e he
  exact (mem_selection _ _).mpr (List.mem_append_right _ ((mem_selection _ _).mp he))

/-- Syntactically at most one key is added, even on invalid input. -/
theorem repairStep_length : (repairStep I xs f).length ≤ xs.length + 1 := by
  simp only [repairStep,List.length_append,List.length_take]
  omega

/-- Under key uniqueness one new key purchases at most one original label. -/
theorem selection_repairStep_card (h : Valid I) :
    (selection I.2.2 (repairStep I xs f)).card ≤ (selection I.2.2 xs).card + 1 := by
  let ys := (repairCandidates I.2.2 (repairShore I xs f) f.2.2).take 1
  have hsub : selection I.2.2 (repairStep I xs f) ⊆ selection I.2.2 xs ∪ selection I.2.2 ys := by
    intro e he
    rw [mem_union,mem_selection,mem_selection]
    exact (List.mem_append.mp ((mem_selection _ _).mp he)).symm
  have hc : (selection I.2.2 ys).card ≤ 1 := by
    rw [← card_image_of_injective _ (key_injective h.2)]
    have hi : (selection I.2.2 ys).image (fun e => e.val.1) ⊆ ys.toFinset := by
      intro k hk
      obtain ⟨e,he,rfl⟩ := mem_image.mp hk
      exact List.mem_toFinset.mpr ((mem_selection _ _).mp he)
    exact (card_le_card hi).trans ((List.toFinset_card_le _).trans (by
      unfold ys
      rw [List.length_take]
      exact min_le_left _ _))
  exact (card_le_card hsub).trans ((card_union_le ..).trans (Nat.add_le_add_left hc _))

/-- The selected replacement belongs to the computed component cut. -/
private theorem repairStep_buys (h : Valid I)
    (hy : f.2.2 ∉ repairShore I xs f)
    (hc : (edgeCut (network I h).paid
      (univ.filter fun v : Vtx I => v.val ∈ repairShore I xs f)).Nonempty) :
    (edgeCut (network I h).paid (univ.filter fun v : Vtx I => v.val ∈ repairShore I xs f) ∩
      selection I.2.2 (repairStep I xs f)).Nonempty := by
  obtain ⟨e,he⟩ := hc
  have hmem := (mem_repairCandidates I h (repairShore I xs f) f.2.2 e.val.1).mpr
    ⟨hy,e,he,rfl⟩
  generalize hs : repairCandidates I.2.2 (repairShore I xs f) f.2.2 = ys at hmem
  cases ys with
  | nil => cases hmem
  | cons k ks =>
    have hk : k ∈ repairCandidates I.2.2 (repairShore I xs f) f.2.2 := hs.symm ▸ List.mem_cons_self
    obtain ⟨_,d,hd,hd'⟩ := (mem_repairCandidates I h _ _ k).mp hk
    refine ⟨d,mem_inter.mpr ⟨hd,(mem_selection _ _).mpr ?_⟩⟩
    rw [hd',repairStep,hs]
    exact List.mem_cons_self

/-- Executable counterpart of Network.repair_one. The designated label
is discharged and at most one new label is purchased. -/
theorem repairStep_spec (h : Valid I) (f : Entry I.2.1) {B : Finset (Entry I.2.1)}
    (hfull : (network I h).Feasible univ)
    (hp : (network I h).Protected (selection I.2.2 xs) (insert f B)) :
    selection I.2.2 xs ⊆ selection I.2.2 (repairStep I xs f.val) ∧
    (selection I.2.2 (repairStep I xs f.val)).card ≤ (selection I.2.2 xs).card + 1 ∧
    (network I h).Protected (selection I.2.2 (repairStep I xs f.val)) B := by
  let x : Vtx I := ⟨f.val.2.1,(h.1.2 _ f.property).1⟩
  let y : Vtx I := ⟨f.val.2.2,(h.1.2 _ f.property).2.1⟩
  let R := univ.filter (fun v : Vtx I => v.val ∈ repairShore I xs f.val)
  have hr (v : Vtx I) : v ∈ R ↔ (repairGraph I xs f.val).induced.Reachable x v :=
    (mem_filter.trans (and_iff_right (mem_univ _))).trans
      (componentFrom_reachable (repairGraph I xs f.val) x v)
  have hxy : (network I h).free f = s(x,y) := rfl
  have hsub := selection_repairStep I xs f.val
  refine ⟨hsub,selection_repairStep_card I xs f.val h,
    (network I h).repair_component hxy (repairGraph_adj I xs h f) R hr hfull hp hsub ?_⟩
  intro hy
  exact repairStep_buys I xs f.val h (fun h => hy (mem_filter.mpr ⟨mem_univ _,h⟩))

/-- No key is added when the two endpoints remain connected. -/
theorem repairStep_skip (hy : f.2.2 ∈ repairShore I xs f) : repairStep I xs f = xs := by
  simp [repairStep,repairCandidates,hy]

/-- Every new key comes from the original paid table, also on malformed input. -/
theorem repairStep_keys (hx : xs ⊆ I.2.2.map Prod.fst) :
    repairStep I xs f ⊆ I.2.2.map Prod.fst := by
  intro k hk
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hk)
    exact List.mem_map.mpr ⟨e,(List.mem_filter.mp he).1,rfl⟩
  · exact hx hk

/-- An already selected row cannot cross a component of the graph
containing it. -/
theorem repairCandidates_fresh (h : Valid I) (f : Entry I.2.1) {k : ℕ}
    (hk : k ∈ repairCandidates I.2.2 (repairShore I xs f.val) f.val.2.2) : k ∉ xs := by
  obtain ⟨_,e,he,rfl⟩ := (mem_repairCandidates I h _ _ k).mp hk
  obtain ⟨u,hu,v,hv,he⟩ := mem_edgeCut.mp he
  intro hxs
  let x : Vtx I := ⟨f.val.2.1,(h.1.2 _ f.property).1⟩
  have ha := (repairGraph_adj I xs h f u v).mpr
    (.inr ⟨e,(mem_selection _ _).mpr hxs,he⟩)
  have hr := (componentFrom_reachable (repairGraph I xs f.val) x u).mp (mem_filter.mp hu).2
  exact (mem_compl.mp hv) (mem_filter.mpr ⟨mem_univ _,
    (componentFrom_reachable (repairGraph I xs f.val) x v).mpr (hr.trans ha.reachable)⟩)

/-- The repair preserves distinctness of the output keys. -/
theorem repairStep_nodup (h : Valid I) (f : Entry I.2.1) (hx : xs.Nodup) :
    (repairStep I xs f.val).Nodup := by
  unfold repairStep
  cases hs : repairCandidates I.2.2 (repairShore I xs f.val) f.val.2.2 with
  | nil => exact hx
  | cons k ks =>
    exact List.nodup_cons.mpr ⟨repairCandidates_fresh I xs h f (by rw [hs]; exact List.mem_cons_self),hx⟩

end MAP.Backend
