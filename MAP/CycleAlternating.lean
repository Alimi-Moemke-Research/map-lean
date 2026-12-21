/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.CycleDegrees

/-!
# Active pieces with zero surplus

In such a piece the join has degree one at each vertex. A free edge
in the join would isolate its two endpoints. The piece contains a paid
edge joining different free pairs, so this is impossible. The two
perfect matchings on the piece therefore form an alternating cycle.
-/

@[expose] public section
namespace MAP.CycleJoin

open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq F] [DecidableEq E]

structure Alternating (G : Network V F E) (x : E → ℝ) (D : Finset V) (P : Finset E) : Prop where
  ne : D.Nonempty
  free : edgeCut G.free D = ∅
  internal : ∀ e ∈ P, ∀ v ∈ G.paid e, v ∈ D
  positive : ∀ e ∈ P, 0 < x e
  degree : ∀ v ∈ D, (incidence G.paid v ∩ P).card = 1
  connected : ∀ S : Finset V, edgeCut G.free S = ∅ → edgeCut G.paid S ∩ P = ∅ →
    ∀ u ∈ D, ∀ v ∈ D, u ∈ S ↔ v ∈ S

variable (G : Network V F E) (J : Finset (F ⊕ E)) (D : Finset V) (x : E → ℝ)

theorem Piece.connected_paid (h : Piece G J D) (S : Finset V)
    (hf : edgeCut G.free S = ∅) (he : edgeCut G.paid S ∩ paid G J D = ∅)
    (u : V) (hu : u ∈ D) (v : V) (hv : v ∈ D) : u ∈ S ↔ v ∈ S := by
  have hf' : edgeCut G.free (S ∩ D) = ∅ := by
    have hc := local_cut G.free univ D (by rw [h.free,empty_inter]) S
    rwa [inter_univ,hf,empty_inter] at hc
  have he' : edgeCut G.paid (S ∩ D) ∩ J.toRight = ∅ := by
    rw [local_cut _ _ D h.closed]
    exact he
  simpa only [mem_inter,hu,hv,and_true] using h.connected _ hf' he' _ hu _ hv

omit [DecidableEq F] [DecidableEq E] in
private theorem not_one_pair (hs : J.toRight ⊆ external G x)
    (hne : (paid G J D).Nonempty) (f : F) : ¬ D ⊆ (G.free f).toFinset := by
  obtain ⟨e,he⟩ := hne
  obtain ⟨he,hv⟩ := mem_inside.mp he
  intro hd
  have hp : (G.paid e).toFinset ⊆ (G.free f).toFinset :=
    fun v h => hd (hv _ (Sym2.mem_toFinset.mp h))
  have heq := eq_of_subset_of_card_le hp (by
    rw [Sym2.card_toFinset_of_not_isDiag _ (G.free_loopless f),
      Sym2.card_toFinset_of_not_isDiag _ (G.paid_loopless e)])
  apply ((mem_external G x).mp (hs he)).2 f
  apply Sym2.ext
  intro v
  rw [← Sym2.mem_toFinset,← Sym2.mem_toFinset,heq]

omit [Fintype E] [DecidableEq E] [DecidableEq F] in
private theorem pair_closed (hp : ∀ v, (incidence G.free v).card = 1) (f : F) :
    edgeCut G.free (G.free f).toFinset = ∅ := by
  refine eq_empty_of_forall_notMem fun g hg => ?_
  obtain ⟨a,ha,b,hb,he⟩ := mem_edgeCut.mp hg
  have hm : G.FreeMatching := fun v => (hp v).le
  have hfg := G.free_unique hm (Sym2.mem_toFinset.mp ha)
    (show a ∈ G.free g by rw [he]; exact Sym2.mem_mk_left ..)
  apply mem_compl.mp hb
  rw [Sym2.mem_toFinset,hfg,he]
  exact Sym2.mem_mk_right ..

theorem alternating (hp : ∀ v, (incidence G.free v).card = 1)
    (hj : Join.IsJoin (ends G) univ J) (hs : J.toRight ⊆ external G x)
    (h : Piece G J D) (hne : (paid G J D).Nonempty) (hd : surplus G J D = 0) :
    Alternating G x D (paid G J D) ∧ (taken G J D).card = 0 ∧ 2 ≤ omitted G J D := by
  have hdeg := h.exact_degrees G J D hp hj hd
  have ht : taken G J D = ∅ := by
    refine eq_empty_of_forall_notMem fun f hf => ?_
    have hsub : (G.free f).toFinset ⊆ D :=
      fun v hv => (mem_inside.mp hf).2 _ (Sym2.mem_toFinset.mp hv)
    have hc : edgeCut G.paid (G.free f).toFinset ∩ paid G J D = ∅ := by
      refine eq_empty_of_forall_notMem fun e he => ?_
      obtain ⟨he,hm⟩ := mem_inter.mp he
      obtain ⟨v,hv,w,_,he⟩ := mem_edgeCut.mp he
      have hf' : f ∈ incidence G.free v ∩ taken G J D :=
        mem_inter.mpr ⟨mem_incidence.mpr ⟨Sym2.mem_toFinset.mp hv,G.free_loopless f⟩,hf⟩
      have he' : e ∈ incidence G.paid v ∩ paid G J D :=
        mem_inter.mpr ⟨mem_incidence.mpr
          ⟨by rw [he]; exact Sym2.mem_mk_left ..,G.paid_loopless e⟩,hm⟩
      have := hdeg v (hsub hv)
      have := card_pos.mpr ⟨f,hf'⟩
      have := card_pos.mpr ⟨e,he'⟩
      omega
    obtain ⟨v,hv⟩ := Sym2.toFinset_nonempty (G.free f)
    exact not_one_pair G J D x hs hne f fun w hw =>
      (h.connected_paid G J D _ (pair_closed G hp f) hc v (hsub hv) w hw).mp hv
  have hc := h.count G J D hp
  have hp' : 2 ≤ (pairs G D).card := by
    have hh := card_pos.mpr h.ne
    obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (pairs G D).card by omega)
    have hu : (G.free f).toFinset ⊆ D :=
      fun v hv => (mem_inside.mp hf).2 _ (Sym2.mem_toFinset.mp hv)
    have hlt := card_lt_card (show (G.free f).toFinset ⊂ D from
      ⟨hu,not_one_pair G J D x hs hne f⟩)
    rw [Sym2.card_toFinset_of_not_isDiag _ (G.free_loopless f)] at hlt
    omega
  refine ⟨⟨h.ne,h.free,fun _ he => (mem_inside.mp he).2,?_,?_,h.connected_paid G J D⟩,
    card_eq_zero.mpr ht,by simpa only [omitted,ht,card_empty,Nat.sub_zero] using hp'⟩
  · exact fun _ he => ((mem_external G x).mp (hs (mem_inside.mp he).1)).1
  · intro v hv
    simpa only [ht,inter_empty,card_empty,zero_add] using hdeg v hv

end MAP.CycleJoin
