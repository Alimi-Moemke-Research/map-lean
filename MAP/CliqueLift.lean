/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.UniformHalf
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Removing parallel edges at a fixed uniform cut demand

Replace every vertex by a mandatory clique. Give each original free or
paid label a distinct port in every clique. Every cut that splits a clique
has at least the required number of free edges. All other cuts retain
exactly their original crossing labels.
-/

@[expose] public section
namespace MAP.CliqueLift

open Finset Cslib.Multigraph Cslib.WeightedCut

abbrev Port (F E : Type) (q : ℕ) := Fin (q + 1) ⊕ (F ⊕ E)
abbrev Vertex (V F E : Type) (q : ℕ) := V × Port F E q
abbrev Internal (V F E : Type) (q : ℕ) :=
  {p : Sym2 (Vertex V F E q) // ¬p.IsDiag ∧ (Sym2.map Prod.fst p).IsDiag}
abbrev Free (V F E : Type) (q : ℕ) := F ⊕ Internal V F E q

variable {V F E : Type} (G : Network V F E) (q : ℕ)

def port (q : ℕ) (e : F ⊕ E) (v : V) : Vertex V F E q := (v,.inr e)

theorem port_injective (e : F ⊕ E) : Function.Injective (port (V := V) q e) :=
  fun _ _ he => congrArg Prod.fst he

def network : Network (Vertex V F E q) (Free V F E q) E where
  free := Sum.elim (fun f => Sym2.map (port q (.inl f : F ⊕ E)) (G.free f)) Subtype.val
  paid e := Sym2.map (port q (.inr e : F ⊕ E)) (G.paid e)
  free_loopless := by
    rintro (f | i)
    · exact mt (Sym2.isDiag_map (port_injective q (.inl f : F ⊕ E))).mp (G.free_loopless f)
    · exact i.property.1
  paid_loopless e :=
    mt (Sym2.isDiag_map (port_injective q (.inr e : F ⊕ E))).mp (G.paid_loopless e)

private theorem port_proj (e : F ⊕ E) (p : Sym2 V) :
    Sym2.map Prod.fst (Sym2.map (port q e) p) = p := by
  obtain ⟨a,b⟩ := p
  rfl

private theorem port_eq {e f : F ⊕ E} {p p' : Sym2 V}
    (h : Sym2.map (port q e) p = Sym2.map (port q f) p') : e = f := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := p'
  simp only [Sym2.map_mk,Sym2.eq_iff,port,Prod.mk.injEq,Sum.inr.injEq] at h
  exact h.elim (fun he => he.1.2) (fun he => he.1.2)

private theorem port_ne_internal {e : F ⊕ E} {p : Sym2 V} (hp : ¬p.IsDiag)
    (i : Internal V F E q) : Sym2.map (port q e) p ≠ i.val := by
  intro h
  have he := i.property.2
  rw [← h,port_proj] at he
  exact hp he

theorem simple : Function.Injective (Sum.elim (network G q).free (network G q).paid) := by
  rintro ((f | i) | e) ((f' | j) | e') h
  · exact congrArg (fun z => Sum.inl (Sum.inl z)) (Sum.inl.inj (port_eq q h))
  · exact (port_ne_internal q (e := .inl f) (G.free_loopless f) j h).elim
  · exact (Sum.inl_ne_inr (port_eq q h)).elim
  · exact (port_ne_internal q (e := .inl f') (G.free_loopless f') i h.symm).elim
  · exact congrArg (fun z => Sum.inl (Sum.inr z)) (Subtype.ext h)
  · exact (port_ne_internal q (e := .inr e') (G.paid_loopless e') i h.symm).elim
  · exact (Sum.inr_ne_inl (port_eq q h)).elim
  · exact (port_ne_internal q (e := .inr e) (G.paid_loopless e) j h).elim
  · exact congrArg Sum.inr (Sum.inr.inj (port_eq q h))

variable [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq F] [DecidableEq E]


omit [DecidableEq V] [DecidableEq F] [DecidableEq E] in
theorem card_vertex (_G : Network V F E) (q : ℕ) (hn : 2 ≤ Fintype.card V) : 2 ≤ Fintype.card (Vertex V F E q) := by
  exact hn.trans (Fintype.card_le_of_injective (fun v : V => ((v,Sum.inl 0) : Vertex V F E q))
    fun _ _ h => congrArg Prod.fst h)

private def lift (F E : Type) [Fintype F] [Fintype E] (q : ℕ) (T : Finset V) :
    Finset (Vertex V F E q) :=
  univ.filter (fun v => v.1 ∈ T)

omit [DecidableEq F] [DecidableEq E] in
private theorem mem_lift {T : Finset V} {v : Vertex V F E q} :
    v ∈ lift F E q T ↔ v.1 ∈ T := by simp [lift]

omit [DecidableEq F] [DecidableEq E] in
private theorem lift_nontrivial {T : Finset V} :
    IsNonTrivialCut (lift F E q T) ↔ IsNonTrivialCut T := by
  constructor
  · rintro ⟨⟨v,hv⟩,hne⟩
    refine ⟨⟨v.1, (mem_lift q).mp hv⟩,fun h => hne (eq_univ_of_forall fun w => ?_)⟩
    exact (mem_lift q).mpr (h.symm ▸ mem_univ w.1)
  · rintro ⟨⟨v,hv⟩,hne⟩
    refine ⟨⟨(v,.inl 0), (mem_lift q).mpr hv⟩,fun h => hne (eq_univ_of_forall fun w => ?_)⟩
    have hw : (w,Sum.inl 0) ∈ lift F E q T := by rw [h]; exact mem_univ _
    exact (mem_lift q).mp hw

private theorem crossing {A I : Type} [Fintype A] [DecidableEq A] [Fintype I]
    {ends : I → Sym2 A} {S : Finset A} {i : I} {a b : A} (h : ends i = s(a,b)) :
    i ∈ edgeCut ends S ↔ ¬ (a ∈ S ↔ b ∈ S) := by
  simp only [mem_edgeCut,h,Sym2.eq_iff,mem_compl]
  constructor
  · rintro ⟨x,hx,y,hy,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ he
    · exact hy (he.mp hx)
    · exact hy (he.mpr hx)
  · intro hn
    by_cases ha : a ∈ S
    · exact ⟨a,ha,b,fun hb => hn (iff_of_true ha hb),.inl ⟨rfl,rfl⟩⟩
    · exact ⟨b,Classical.byContradiction fun hb => hn (iff_of_false ha hb),a,ha,.inr ⟨rfl,rfl⟩⟩

private theorem lift_free (T : Finset V) :
    edgeCut (network G q).free (lift F E q T) =
      (edgeCut G.free T).map Function.Embedding.inl := by
  ext i
  cases i with
  | inl f =>
    obtain ⟨a,b,h⟩ : ∃ a b, G.free f = s(a,b) := by
      obtain ⟨a,b⟩ := G.free f
      exact ⟨a,b,rfl⟩
    have he : (network G q).free (.inl f) =
        s(port q (.inl f : F ⊕ E) a,port q (.inl f : F ⊕ E) b) :=
      congrArg (Sym2.map (port q (.inl f : F ⊕ E))) h
    rw [crossing he,mem_lift,mem_lift,← Function.Embedding.inl_apply (β := Internal V F E q),mem_map',crossing h]
    rfl
  | inr i =>
    have hn : Sum.inr i ∉ edgeCut (network G q).free (lift F E q T) := by
      intro he
      obtain ⟨a,ha,b,hb,h⟩ := mem_edgeCut.mp he
      have hh := i.property.2
      change i.val = s(a,b) at h
      rw [h,Sym2.map_mk,Sym2.mk_isDiag_iff] at hh
      rw [mem_lift,hh] at ha
      exact (mem_compl.mp hb) ((mem_lift q).mpr ha)
    simp [hn]

private theorem lift_paid (T : Finset V) :
    edgeCut (network G q).paid (lift F E q T) = edgeCut G.paid T := by
  ext e
  obtain ⟨a,b,h⟩ : ∃ a b, G.paid e = s(a,b) := by
    obtain ⟨a,b⟩ := G.paid e
    exact ⟨a,b,rfl⟩
  have he : (network G q).paid e =
      s(port q (.inr e : F ⊕ E) a,port q (.inr e : F ⊕ E) b) :=
    congrArg (Sym2.map (port q (.inr e : F ⊕ E))) h
  rw [crossing he,mem_lift,mem_lift,crossing h]
  rfl

/-- If a clique is split, count the direct crossing edge and one crossing
edge on each two-edge path through any other port. -/
private theorem split_cut (S : Finset (Vertex V F E q)) (v : V) (a b : Port F E q)
    (ha : (v,a) ∈ S) (hb : (v,b) ∉ S) : q ≤ (edgeCut (network G q).free S).card := by
  let R := (univ : Finset (Port F E q)).erase a
  have hR : q ≤ R.card := by
    rw [show R = univ.erase a from rfl,card_erase_of_mem (mem_univ _),card_univ]
    simp only [Port,Fintype.card_sum,Fintype.card_fin]
    omega
  let src (c : Port F E q) := if (v,c) ∈ S then c else a
  let dst (c : Port F E q) := if (v,c) ∈ S then b else c
  have hs (c : Port F E q) : (v,src c) ∈ S := by unfold src; split <;> assumption
  have ht (c : Port F E q) : (v,dst c) ∉ S := by unfold dst; split <;> assumption
  let edge (c : Port F E q) : Internal V F E q :=
    ⟨s((v,src c),(v,dst c)),fun h => ht c ((Sym2.mk_isDiag_iff.mp h) ▸ hs c),
      Sym2.mk_isDiag_iff.mpr rfl⟩
  apply hR.trans
  refine card_le_card_of_injOn (fun c => Sum.inr (edge c)) ?_ ?_
  · intro c _
    exact mem_edgeCut.mpr ⟨_,hs c,_,mem_compl.mpr (ht c),rfl⟩
  · intro c hc d hd he
    have hc' : c ≠ a := (mem_erase.mp hc).1
    have hd' : d ≠ a := (mem_erase.mp hd).1
    have he' : s((v,src c),(v,dst c)) = s((v,src d),(v,dst d)) :=
      congrArg Subtype.val (Sum.inr.inj he)
    rcases Sym2.eq_iff.mp he' with ⟨h₁,h₂⟩ | ⟨h₁,_⟩
    · by_cases cS : (v,c) ∈ S <;> by_cases dS : (v,d) ∈ S <;>
        simp [src,dst,cS,dS,hc',hd'.symm] at h₁ h₂ <;> assumption
    · exact (ht d (h₁ ▸ hs c)).elim

private theorem cut_cases (S : Finset (Vertex V F E q)) (hS : IsNonTrivialCut S) :
    q ≤ (edgeCut (network G q).free S).card ∨
    ∃ T : Finset V, IsNonTrivialCut T ∧ S = lift F E q T := by
  by_cases h : ∃ v a b, (v,a) ∈ S ∧ (v,b) ∉ S
  · obtain ⟨v,a,b,ha,hb⟩ := h
    exact .inl (split_cut G q S v a b ha hb)
  let T := univ.filter (fun v => (v,Sum.inl 0) ∈ S)
  have he : S = lift F E q T := by
    ext ⟨v,c⟩
    rw [mem_lift,mem_filter,and_iff_right (mem_univ _)]
    constructor
    · exact fun hc => Classical.byContradiction fun hz => h ⟨v,c,_,hc,hz⟩
    · exact fun hz => Classical.byContradiction fun hc => h ⟨v,_,c,hz,hc⟩
  rw [he] at hS
  exact .inr ⟨T, (lift_nontrivial q).mp hS, he⟩

/-- The two boxed LP feasible regions are identical on the same paid coordinates. -/
theorem uniformLP_iff (x : E → ℝ) : (network G q).UniformLP q x ↔ G.UniformLP q x := by
  constructor
  · intro hx
    refine ⟨hx.1,fun T hT => ?_⟩
    have hc := hx.2 _ ((lift_nontrivial q).mpr hT)
    rwa [lift_free,lift_paid,card_map] at hc
  · intro hx
    refine ⟨hx.1,fun S hS => ?_⟩
    rcases cut_cases G q S hS with h | ⟨T,hT,rfl⟩
    · exact (Nat.cast_le.mpr h).trans (le_add_of_nonneg_right
        (sum_nonneg fun e _ => (hx.1 e).1))
    · rw [lift_free,lift_paid,card_map]
      exact hx.2 T hT

/-- Exactly the same subsets of paid labels meet the prescribed demand. -/
theorem uniformFeasible_iff (Q : Finset E) :
    (network G q).UniformFeasible q Q ↔ G.UniformFeasible q Q := by
  constructor
  · intro hx T hT
    have hc := hx _ ((lift_nontrivial q).mpr hT)
    rwa [lift_free,lift_paid,card_map] at hc
  · intro hx S hS
    rcases cut_cases G q S hS with h | ⟨T,hT,rfl⟩
    · exact h.trans (Nat.le_add_right _ _)
    · rw [lift_free,lift_paid,card_map]
      exact hx T hT

end MAP.CliqueLift
