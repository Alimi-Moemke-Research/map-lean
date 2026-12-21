/- SPDX-License-Identifier: Apache-2.0 -/
module

public import SparseInput
public import RepairBackend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Shores exposed by removing medium labels

We retain all free and fixed edges. Only the medium edges with names
in the deletion list can disappear. The vertices outside the root
component give the largest shore avoiding the root that has no
remaining crossing edge.
-/

@[expose] public section
namespace MAP.Backend.Thin

open Finset Cslib.Multigraph Cslib.WeightedCut Cslib.Complexity Turing.MultiTapeTM

abbrev TripleInput := (Input × List ℕ) × List ℕ
abbrev encTripleInput := encProd (encProd encInput encNames) encNames

variable (I : Input) (T M D : List ℕ)

def residual : Cslib.Complexity.Graph :=
  ⟨I.1,I.2.1.map Prod.snd ++
    (I.2.2.filter fun e => decide (e.1 ∈ T ∨ (e.1 ∈ M ∧ e.1 ∉ D))).map Prod.snd⟩

def away : List ℕ :=
  I.1.filter fun v => decide (v ∉ componentFrom (residual I T M D) I.1 (I.1.headD 0))

@[fun_prop] theorem residual_polytime :
    ComputableInPolyTime (fun x : TripleInput × List ℕ =>
      residual x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encTripleInput encNames) encGraph := by
  unfold residual
  fun_prop

@[fun_prop] theorem away_polytime :
    ComputableInPolyTime (fun x : TripleInput × List ℕ => away x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd encTripleInput encNames) encNames := by
  have h := ComputableInPolyTime.fst encTripleInput encNames
  have hv := h.fst'.fst'.fst'
  have hr := (ComputableInPolyTime.headD (encA := encNat) 0).comp hv
  have hc := componentFrom_polytime.comp ((residual_polytime.prod hv).prod hr)
  exact ComputableInPolyTime.filterWith
    (show ComputableInPolyTime (fun x : List ℕ × ℕ => decide (x.2 ∉ x.1))
      (encProd encNames encNat) encBool by fun_prop) hc hv

theorem away_sublist : (away I T M D).Sublist I.1 := List.filter_sublist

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

variable (h : Valid I)

theorem residual_adj (u v : Vtx I) :
    (residual I T M D).induced.Adj u v ↔
      (∃ f, (network I h).free f = s(u,v)) ∨
      ∃ e, (e ∈ selection I.2.2 T ∨ (e ∈ selection I.2.2 M ∧ e ∉ selection I.2.2 D)) ∧
        (network I h).paid e = s(u,v) := by
  have hf := table_adj h.1 (fun _ => true) u v
  simp only [List.filter_true,true_and] at hf
  change (residual I T M D).toSimpleGraph.Adj u.val v.val ↔ _
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [residual,List.mem_append]
  rw [or_or_or_comm,hf,table_adj h.2]
  simp only [decide_eq_true_eq,mem_selection,network]
  refine and_iff_right_of_imp ?_
  rintro (⟨f,hf⟩ | ⟨e,_,he⟩) heq
  · exact endpoints_loopless h.1 f (by rw [hf,Sym2.mk_isDiag_iff]; exact Subtype.ext heq)
  · exact endpoints_loopless h.2 e (by rw [he,Sym2.mk_isDiag_iff]; exact Subtype.ext heq)

theorem residual_closed (S : Finset (Vtx I)) :
    (∀ u ∈ S, ∀ v ∉ S, ¬ (residual I T M D).induced.Adj u v) ↔
      (edgeCut (network I h).free S).card +
        (edgeCut (network I h).paid S ∩ selection I.2.2 T).card = 0 ∧
      edgeCut (network I h).paid S ∩ selection I.2.2 M ⊆ selection I.2.2 D := by
  rw [Nat.add_eq_zero_iff,card_eq_zero,card_eq_zero]
  constructor
  · intro hs
    refine ⟨⟨eq_empty_of_forall_notMem ?_,eq_empty_of_forall_notMem ?_⟩,?_⟩
    · intro f hf
      obtain ⟨u,hu,v,hv,he⟩ := mem_edgeCut.mp hf
      exact hs _ hu _ (mem_compl.mp hv) ((residual_adj I T M D h u v).mpr (.inl ⟨f,he⟩))
    · intro e he
      obtain ⟨hc,ht⟩ := mem_inter.mp he
      obtain ⟨u,hu,v,hv,hp⟩ := mem_edgeCut.mp hc
      exact hs _ hu _ (mem_compl.mp hv)
        ((residual_adj I T M D h u v).mpr (.inr ⟨e,.inl ht,hp⟩))
    · intro e he
      obtain ⟨hc,hm⟩ := mem_inter.mp he
      obtain ⟨u,hu,v,hv,hp⟩ := mem_edgeCut.mp hc
      by_contra hd
      exact hs _ hu _ (mem_compl.mp hv)
        ((residual_adj I T M D h u v).mpr (.inr ⟨e,.inr ⟨hm,hd⟩,hp⟩))
  · rintro ⟨⟨hf,ht⟩,hm⟩ u hu v hv hadj
    rcases (residual_adj I T M D h u v).mp hadj with ⟨f,he⟩ | ⟨e,hsel,he⟩
    · have hcut : f ∈ edgeCut (network I h).free S :=
        mem_edgeCut.mpr ⟨u,hu,v,mem_compl.mpr hv,he⟩
      simp [hf] at hcut
    · have hcut : e ∈ edgeCut (network I h).paid S :=
        mem_edgeCut.mpr ⟨u,hu,v,mem_compl.mpr hv,he⟩
      rcases hsel with hsel | ⟨hsel,hd⟩
      · exact notMem_empty e (ht ▸ mem_inter.mpr ⟨hcut,hsel⟩)
      · exact hd (hm (mem_inter.mpr ⟨hcut,hsel⟩))

def root (hv : I.1 ≠ []) : Vtx I := ⟨I.1.headD 0,by
  cases hI : I.1 with
  | nil => exact (hv hI).elim
  | cons _ _ => exact List.mem_cons_self⟩

variable (hv : I.1 ≠ [])

theorem mem_away (u : Vtx I) :
    u ∈ shore I (away I T M D) ↔ ¬ (residual I T M D).induced.Reachable (root I hv) u := by
  rw [← componentFrom_reachable (residual I T M D) (root I hv) u]
  simp only [mem_shore,away,List.mem_filter,decide_eq_true_eq,and_iff_right u.property,root]
  rfl

theorem away_spec :
    let U := shore I (away I T M D)
    root I hv ∉ U ∧
    (edgeCut (network I h).free U).card +
      (edgeCut (network I h).paid U ∩ selection I.2.2 T).card = 0 ∧
    edgeCut (network I h).paid U ∩ selection I.2.2 M ⊆ selection I.2.2 D := by
  refine ⟨fun h => (mem_away I T M D hv _).mp h .rfl, (residual_closed I T M D h _).mp ?_⟩
  intro u hu v hv' hadj
  rw [mem_away I T M D hv] at hu hv'
  exact hu ((not_not.mp hv').trans hadj.symm.reachable)

theorem subset_away (S : Finset (Vtx I)) (hr : root I hv ∉ S)
    (hz : (edgeCut (network I h).free S).card +
      (edgeCut (network I h).paid S ∩ selection I.2.2 T).card = 0)
    (hd : edgeCut (network I h).paid S ∩ selection I.2.2 M ⊆ selection I.2.2 D) :
    S ⊆ shore I (away I T M D) := by
  have hc := (residual_closed I T M D h S).mpr ⟨hz,hd⟩
  intro u hu
  rw [mem_away I T M D hv]
  intro ha
  obtain ⟨p⟩ := ha
  have hw {a b : Vtx I} (w : (residual I T M D).induced.Walk a b) :
      a ∉ S → b ∉ S := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (fun hy => hc _ hy _ hx h.symm)
  exact hw p hr hu

end MAP.Backend.Thin
