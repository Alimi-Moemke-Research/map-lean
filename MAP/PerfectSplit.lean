/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.Spec
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Splitting a single unmatched vertex

The new vertex is `none`. Old vertices and the original labels survive.
Each paid label at the split vertex has a second realization incident
with the new vertex. The new free label joins the two copies.
-/

@[expose] public section
namespace MAP.PerfectSplit

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.EvenCuts

variable {V F E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V F E) (v : V)

abbrev Extra := ↥(edgeCut G.paid {v})
abbrev Paid := E ⊕ Extra G v

def original : Paid G v → E := Sum.elim id Subtype.val
def collapse (a : Option V) : V := a.getD v
def reroute (u : V) : Option V := if u = v then none else some u

omit [Fintype V] [DecidableEq V] in
theorem map_old (a : Sym2 V) :
    Sym2.map (collapse v) (Sym2.map some a) = a := by
  obtain ⟨u,w⟩ := a
  rfl

omit [Fintype V] in
theorem map_new (a : Sym2 V) :
    Sym2.map (collapse v) (Sym2.map (reroute v) a) = a := by
  have he (u) : collapse v (reroute v u) = u := by
    by_cases h : u = v <;> simp [reroute,collapse,h]
  obtain ⟨u,w⟩ := a
  simp only [Sym2.map_mk,he]

theorem nondiag {X Y : Type} (a : Sym2 X) (f : X → Y) (g : Y → X)
    (h : Sym2.map g (Sym2.map f a) = a) (ha : ¬ a.IsDiag) :
    ¬ (Sym2.map f a).IsDiag := by
  intro hd
  apply ha
  rw [← h]
  generalize Sym2.map f a = z at *
  obtain ⟨u,w⟩ := z
  rw [Sym2.mk_isDiag_iff] at hd
  rw [Sym2.map_mk,Sym2.mk_isDiag_iff,hd]

def split : Network (Option V) (Option F) (Paid G v) where
  free
    | none => s(none,some v)
    | some f => Sym2.map some (G.free f)
  paid
    | .inl e => Sym2.map some (G.paid e)
    | .inr i => Sym2.map (reroute v) (G.paid i.val)
  free_loopless
    | none => by simp [Sym2.mk_isDiag_iff]
    | some f => nondiag _ _ _ (map_old v _) (G.free_loopless f)
  paid_loopless
    | .inl e => nondiag _ _ _ (map_old v _) (G.paid_loopless e)
    | .inr i => nondiag _ _ _ (map_new v _) (G.paid_loopless i.val)

theorem contract_paid (e : Paid G v) :
    Sym2.map (collapse v) ((split G v).paid e) = G.paid (original G v e) := by
  cases e with
  | inl e => exact map_old v _
  | inr i => exact map_new v _

theorem extra_ends (i : Extra G v) :
    ∃ u, u ≠ v ∧ G.paid i.val = s(v,u) ∧ (split G v).paid (.inr i) = s(none,some u) := by
  obtain ⟨w,hw,u,hu,he⟩ := mem_edgeCut.mp i.property
  obtain rfl := mem_singleton.mp hw
  have hne := mt mem_singleton.mpr (mem_compl.mp hu)
  exact ⟨u,hne,he,by simp [split,he,reroute,hne]⟩

omit [Fintype V] [DecidableEq V] in
private theorem no_none (a : Sym2 V) : none ∉ Sym2.map some a := by
  obtain ⟨u,w⟩ := a
  simp [Sym2.mem_iff]

private theorem diff_kind (e : E) (i : Extra G v) :
    (split G v).paid (.inl e) ≠ (split G v).paid (.inr i) := by
  obtain ⟨u,_,_,he⟩ := extra_ends G v i
  intro h
  have hn : none ∉ (split G v).paid (.inl e) := no_none _
  rw [h,he] at hn
  exact hn (Sym2.mem_iff.mpr (.inl rfl))

/-- The transformation preserves simplicity, including disjointness
between free and paid unordered pairs. -/
theorem simple (hs : Function.Injective (Sum.elim G.free G.paid)) :
    Function.Injective (Sum.elim (split G v).free (split G v).paid) := by
  have sep (e : Paid G v) : (split G v).free none ≠ (split G v).paid e := by
    intro he
    have h := (congrArg (Sym2.map (collapse v)) he).trans (contract_paid G v e)
    apply G.paid_loopless (original G v e)
    rw [← h]
    exact Sym2.mk_isDiag_iff.mpr rfl
  have ds (f : F) (e : Paid G v) : (split G v).free (some f) ≠ (split G v).paid e := by
    intro he
    have h := (map_old v (G.free f)).symm.trans
      ((congrArg (Sym2.map (collapse v)) he).trans (contract_paid G v e))
    exact Sum.inl_ne_inr (hs (a₁ := .inl f) (a₂ := .inr (original G v e)) h)
  have old (f : F) : (split G v).free none ≠ (split G v).free (some f) := by
    intro he
    have hn : none ∉ (split G v).free (some f) := no_none _
    rw [← he] at hn
    exact hn (Sym2.mem_iff.mpr (.inl rfl))
  rintro (f | e) (g | d) h
  · cases f <;> cases g
    · rfl
    · exact (old _ h).elim
    · exact (old _ h.symm).elim
    · rename_i f g
      have hf := (map_old v (G.free f)).symm.trans
        ((congrArg (Sym2.map (collapse v)) h).trans (map_old v (G.free g)))
      exact congrArg (fun z => Sum.inl (some z))
        (Sum.inl.inj (hs (a₁ := .inl f) (a₂ := .inl g) hf))
  · cases f
    · exact (sep _ h).elim
    · exact (ds _ _ h).elim
  · cases g
    · exact (sep _ h.symm).elim
    · exact (ds _ _ h.symm).elim
  · have eq := (contract_paid G v e).symm.trans
      ((congrArg (Sym2.map (collapse v)) h).trans (contract_paid G v d))
    have hj := Sum.inr.inj (hs (a₁ := .inr (original G v e))
      (a₂ := .inr (original G v d)) eq)
    cases e <;> cases d
    · exact congrArg (fun z => Sum.inr (Sum.inl z)) hj
    · exact (diff_kind _ _ _ _ h).elim
    · exact (diff_kind _ _ _ _ h.symm).elim
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext hj)

variable [Fintype F]

theorem incidence_none :
    incidence (split G v).free none = {none} := by
  ext f
  rw [mem_incidence]
  cases f with
  | none => simp [split,Sym2.mem_iff, Sym2.mk_isDiag_iff]
  | some i => simp [split]

theorem incidence_split :
    incidence (split G v).free (some v) =
      insertNone (incidence G.free v) := by
  ext f
  rw [mem_incidence,and_iff_left ((split G v).free_loopless f)]
  cases f with
  | none => simp [split,Sym2.mem_iff]
  | some i =>
    simp [split,mem_incidence,G.free_loopless]

theorem incidence_other (u : V) (hne : u ≠ v) :
    incidence (split G v).free (some u) =
      (incidence G.free u).map ⟨some, Option.some_injective _⟩ := by
  ext f
  rw [mem_incidence,and_iff_left ((split G v).free_loopless f)]
  cases f with
  | none => simp [split,Sym2.mem_iff,hne]
  | some i => simp [split,mem_incidence,G.free_loopless]

theorem matching (hg : G.FreeMatching) (hv : (incidence G.free v).card = 0) :
    (split G v).FreeMatching := by
  rintro (_|u)
  · rw [incidence_none,card_singleton]
  by_cases hu : u = v
  · rw [hu,incidence_split,card_insertNone,hv]
  · rw [incidence_other G v u hu,card_map]
    exact hg u

omit [Fintype E] in
def unmatched : Finset V := univ.filter (fun u => (incidence G.free u).card = 0)

theorem fewer (hv : (incidence G.free v).card = 0) :
    (unmatched (split G v)).card < (unmatched G).card := by
  have hs : unmatched (split G v) ⊆
      ((unmatched G).erase v).map ⟨some,Option.some_injective _⟩ := by
    rintro (_|u)
    · simp [unmatched,incidence_none]
    by_cases hu : u = v
    · simp [unmatched,hu,incidence_split]
    · simp [unmatched,incidence_other G v u hu,hu]
  have h := card_le_card hs
  rw [card_map] at h
  exact h.trans_lt (card_erase_lt_of_mem (by simp [unmatched,hv]))

/-- Lift an original cut without splitting the pair. -/
def expand (T : Finset V) : Finset (Option V) := univ.filter fun u => collapse v u ∈ T

/-- Restrict any cut of the split graph to the original vertices. -/
def restrict (S : Finset (Option V)) : Finset V := univ.filter fun u => some u ∈ S

@[simp] theorem mem_restrict {S : Finset (Option V)} {u : V} :
    u ∈ restrict S ↔ some u ∈ S := by simp [restrict]

@[simp] theorem mem_expand {T : Finset V} {u : Option V} :
    u ∈ expand v T ↔ collapse v u ∈ T := by simp [expand]

@[simp] theorem restrict_expand (T : Finset V) : restrict (expand v T) = T := by
  ext u
  simp [collapse]

theorem expand_nontrivial {T : Finset V} (ht : IsNonTrivialCut T) :
    IsNonTrivialCut (expand v T) := by
  obtain ⟨u,hu⟩ := ht.1
  refine ⟨⟨some u,mem_expand _ |>.mpr hu⟩,fun h => ht.2 ?_⟩
  exact eq_univ_of_forall fun z => (mem_expand v (u := some z)).mp
    (by rw [h]; exact mem_univ _)

theorem restrict_nontrivial {S : Finset (Option V)} (hs : IsNonTrivialCut S)
    (he : none ∈ S ↔ some v ∈ S) : IsNonTrivialCut (restrict S) := by
  constructor
  · obtain ⟨_|u,hu⟩ := hs.1
    · exact ⟨v,mem_restrict.mpr (he.mp hu)⟩
    · exact ⟨u,mem_restrict.mpr hu⟩
  · intro hm
    have hu (u : V) := mem_restrict.mp (show u ∈ restrict S by rw [hm]; exact mem_univ _)
    apply hs.2
    exact eq_univ_of_forall fun z => by cases z with
      | none => exact he.mpr (hu v)
      | some u => exact hu u

theorem restrict_inverse {S : Finset (Option V)} (he : none ∈ S ↔ some v ∈ S) :
    expand v (restrict S) = S := by
  ext u
  cases u with
  | none => simpa [collapse] using he.symm
  | some z => simp [collapse]

omit [Fintype F] in
theorem old_cut (e : E) (S : Finset (Option V)) :
    Sum.inl e ∈ edgeCut (split G v).paid S ↔ e ∈ edgeCut G.paid (restrict S) := by
  obtain ⟨a,b,h⟩ : ∃ a b, G.paid e = s(a,b) := by
    obtain ⟨a,b⟩ := G.paid e
    exact ⟨a,b,rfl⟩
  have he : (split G v).paid (.inl e) = s(some a,some b) := by simp [split,h]
  simp only [mem_cut_of_eq he,mem_cut_of_eq h,mem_restrict]

omit [Fintype F] in
theorem paid_cut (d : Paid G v) (T : Finset V) :
    d ∈ edgeCut (split G v).paid (expand v T) ↔ original G v d ∈ edgeCut G.paid T := by
  obtain ⟨a,b,h⟩ : ∃ a b, (split G v).paid d = s(a,b) := by
    obtain ⟨a,b⟩ := (split G v).paid d
    exact ⟨a,b,rfl⟩
  have he := contract_paid G v d
  rw [h,Sym2.map_mk] at he
  simp only [mem_cut_of_eq h,mem_cut_of_eq he.symm,mem_expand]

theorem free_count (S : Finset (Option V)) :
    (edgeCut (split G v).free S).card =
      (if none ∈ S ↔ some v ∈ S then 0 else 1) + (edgeCut G.free (restrict S)).card := by
  classical
  have old (f : F) : some f ∈ edgeCut (split G v).free S ↔ f ∈ edgeCut G.free (restrict S) := by
    obtain ⟨a,b,h⟩ : ∃ a b, G.free f = s(a,b) := by
      obtain ⟨a,b⟩ := G.free f
      exact ⟨a,b,rfl⟩
    have hf : (split G v).free (some f) = s(some a,some b) := by simp [split,h]
    simp only [mem_cut_of_eq hf,mem_cut_of_eq h,mem_restrict]
  have hc : (edgeCut (split G v).free S).card =
      ∑ i, if i ∈ edgeCut (split G v).free S then 1 else 0 := by simp
  rw [hc,Fintype.sum_option]
  simp only [old,mem_cut_of_eq (show (split G v).free none = s(none,some v) from rfl)]
  by_cases hn : none ∈ S <;> by_cases hv : some v ∈ S <;> simp [hv,hn]

theorem free_expand (T : Finset V) :
    (edgeCut (split G v).free (expand v T)).card = (edgeCut G.free T).card := by
  rw [free_count,restrict_expand]
  simp [collapse]

section Aggregation
variable [DecidableEq E] {M : Type} [AddCommMonoid M]

/-- Merge the weights of all realizations of one old paid label. -/
def merge (y : Paid G v → M) (e : E) : M :=
  ∑ d ∈ univ.filter (fun d => original G v d = e), y d

omit [Fintype F] in
theorem merge_sum (y : Paid G v → M) :
    (∑ e, merge G v y e) = ∑ d, y d := sum_fiberwise univ _ _

omit [Fintype F] in
theorem merge_cut (y : Paid G v → M) (T : Finset V) :
    (∑ e ∈ edgeCut G.paid T, merge G v y e) =
      ∑ d ∈ edgeCut (split G v).paid (expand v T), y d := by
  classical
  unfold merge
  simp only [sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq,← paid_cut G v _ T]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]

end Aggregation
end MAP.PerfectSplit
