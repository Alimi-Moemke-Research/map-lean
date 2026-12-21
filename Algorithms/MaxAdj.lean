/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WeightSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Maximum adjacency search on a weighted edge list

Store the visited vertices in reverse order. Each step prepends the first
unvisited vertex of maximum weight into the visited set. The number of
steps is the length of the input list, which can contain repeated names.
-/

@[expose] public section
namespace MAP.Backend.WCut

open Cslib.Complexity Turing.MultiTapeTM

/-- Each new vertex maximizes the weight of the edges to its predecessors. -/
inductive Greedy (G : WGraph) : List ℕ → Prop
  | nil : Greedy G []
  | cons {q : ℕ} {P : List ℕ} (hq : q ∈ G.1) (hn : q ∉ P)
      (hmax : ∀ v ∈ G.1, v ∉ P → attach G.2 P v ≤ attach G.2 P q)
      (hp : Greedy G P) : Greedy G (q :: P)

variable {G : WGraph} {P Q : List ℕ} {q : ℕ}

theorem Greedy.nodup (h : Greedy G P) : P.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons _ hn _ _ ih => exact List.nodup_cons.mpr ⟨hn,ih⟩

theorem Greedy.subset (h : Greedy G P) : P ⊆ G.1 := by
  induction h with
  | nil => exact List.nil_subset _
  | cons hq _ _ _ ih => exact List.cons_subset.mpr ⟨hq,ih⟩

theorem Greedy.tail (h : Greedy G (q :: P)) : Greedy G P := by
  cases h with
  | cons _ _ _ hp => exact hp

theorem Greedy.suffix (h : Greedy G P) (hs : Q <:+ P) : Greedy G Q := by
  obtain ⟨R,rfl⟩ := hs
  induction R with
  | nil => exact h
  | cons _ _ ih => exact ih h.tail

theorem Greedy.head (h : Greedy G (q :: P)) :
    q ∈ G.1 ∧ q ∉ P ∧ ∀ v ∈ G.1, v ∉ P → attach G.2 P v ≤ attach G.2 P q := by
  cases h with
  | cons hq hn hm _ => exact ⟨hq,hn,hm⟩

variable (G P)

def unvisited : List ℕ := G.1.filter fun v => decide (v ∉ P)

def maximizers : List ℕ :=
  (unvisited G P).filter fun q =>
    (unvisited G P).all fun v => decide (¬ attach G.2 P q < attach G.2 P v)

/-- Once all names are visited, further steps leave the order unchanged. -/
def advance (_ : ℕ) : List ℕ := (maximizers G P).take 1 ++ P

/-- Reverse maximum adjacency order, with ties broken by input order. -/
def order : List ℕ := G.1.foldl (advance G) []

private theorem mem_unvisited {v : ℕ} : v ∈ unvisited G P ↔ v ∈ G.1 ∧ v ∉ P := by
  simp [unvisited]

private theorem mem_maximizers :
    q ∈ maximizers G P ↔
      q ∈ G.1 ∧ q ∉ P ∧ ∀ v ∈ G.1, v ∉ P → attach G.2 P v ≤ attach G.2 P q := by
  simp only [maximizers,List.mem_filter,mem_unvisited,List.all_eq_true,decide_eq_true_eq,
    not_lt,and_imp,and_assoc]

private theorem has_maximizer (hv : q ∈ G.1) (hn : q ∉ P) : maximizers G P ≠ [] := by
  have h : (unvisited G P).toFinset.Nonempty :=
    ⟨q,List.mem_toFinset.mpr ((mem_unvisited G P).mpr ⟨hv,hn⟩)⟩
  obtain ⟨v,hv,hm⟩ := Finset.exists_max_image _ (attach G.2 P) h
  obtain ⟨hv,hp⟩ := (mem_unvisited G P).mp (List.mem_toFinset.mp hv)
  have he : v ∈ maximizers G P :=
    (mem_maximizers G P).mpr ⟨hv,hp,fun w hw hn => hm w
      (List.mem_toFinset.mpr ((mem_unvisited G P).mpr ⟨hw,hn⟩))⟩
  exact List.ne_nil_of_mem he

private theorem advance_greedy (hp : Greedy G P) (i : ℕ) :
    Greedy G (advance G P i) := by
  unfold advance
  cases h : maximizers G P with
  | nil => exact hp
  | cons q qs =>
    have hq : q ∈ maximizers G P := h ▸ List.mem_cons_self ..
    obtain ⟨hq,hn,hm⟩ := (mem_maximizers G P).mp hq
    exact .cons hq hn hm hp

private theorem fold_greedy (ticks : List ℕ) (hp : Greedy G P) :
    Greedy G (ticks.foldl (advance G) P) := by
  induction ticks generalizing P with
  | nil => exact hp
  | cons i _ ih => exact ih _ (advance_greedy G P hp i)

theorem order_greedy : Greedy G (order G) := fold_greedy G [] G.1 .nil

theorem order_nodup : (order G).Nodup := (order_greedy G).nodup

theorem order_subset : order G ⊆ G.1 := (order_greedy G).subset

theorem order_suffix (hs : q :: P <:+ order G) :
    q ∈ G.1 ∧ q ∉ P ∧ ∀ v ∈ G.1, v ∉ P → attach G.2 P v ≤ attach G.2 P q :=
  ((order_greedy G).suffix hs).head

/-- While some name is still missing, every step has added one vertex. -/
private theorem length_of_missing (ticks : List ℕ) (hq : q ∈ G.1)
    (hn : q ∉ ticks.foldl (advance G) []) :
    (ticks.foldl (advance G) []).length = ticks.length := by
  induction ticks using List.reverseRecOn with
  | nil => rfl
  | append_singleton ticks i ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,advance] at hn ⊢
    have h := fun h => hn (List.mem_append_right _ h)
    have hm := has_maximizer G _ hq h
    rw [List.length_append,List.length_take,ih h,List.length_append,List.length_singleton]
    have := List.length_pos_iff.mpr hm
    omega

/-- Repeated declarations only increase the number of available steps. -/
theorem order_covers : G.1 ⊆ order G := by
  intro v hv
  by_contra hn
  have he : (order G).length = G.1.length := length_of_missing G G.1 hv hn
  have hd := List.nodup_cons.mpr ⟨hn,order_nodup G⟩
  have hs := (List.subperm_of_subset hd (List.cons_subset.mpr ⟨hv,order_subset G⟩)).length_le
  rw [List.length_cons,he] at hs
  omega

@[simp] theorem mem_order : q ∈ order G ↔ q ∈ G.1 :=
  ⟨fun h => order_subset G h,fun h => order_covers G h⟩

/-- Reordering a sublist leaves its encoded length unchanged. -/
theorem Greedy.length_enc {G : WGraph} {P : List ℕ} (h : Greedy G P) :
    (encNames P).length ≤ (encNames G.1).length := by
  obtain ⟨xs,hperm,hsub⟩ := List.subperm_of_subset h.nodup h.subset
  have he : (encNames xs).length = (encNames P).length := by
    rw [length_encList,length_encList]
    exact (hperm.map _).sum_eq
  exact he ▸ length_encList_sublist encNat hsub

private theorem unvisited_polytime :
    ComputableInPolyTime (fun x : WGraph × List ℕ => unvisited x.1 x.2)
      (encProd encWGraph encNames) encNames := by
  unfold unvisited
  fun_prop

private theorem maximizers_polytime :
    ComputableInPolyTime (fun x : WGraph × List ℕ => maximizers x.1 x.2)
      (encProd encWGraph encNames) encNames := by
  have hp := ComputableInPolyTime.fst (encProd encWGraph encNames) encNat
  have hq := ComputableInPolyTime.fst (encProd (encProd encWGraph encNames) encNat) encNat
  have hv := ComputableInPolyTime.snd (encProd (encProd encWGraph encNames) encNat) encNat
  have he := hq.fst'.fst'.snd'.prod hq.fst'.snd'
  have ht := ComputableInPolyTime.decide_not (ComputableInPolyTime.binary_lt'
    (attach_polytime.comp (he.prod hq.snd')) (attach_polytime.comp (he.prod hv)))
  have hall := ComputableInPolyTime.allWith ht ComputableInPolyTime.id'
    (unvisited_polytime.comp hp)
  exact ComputableInPolyTime.filterWith hall ComputableInPolyTime.id' unvisited_polytime

private theorem advance_polytime :
    ComputableInPolyTime (fun x : (WGraph × List ℕ) × ℕ => advance x.1.1 x.1.2 x.2)
      (encProd (encProd encWGraph encNames) encNat) encNames := by
  have hp := ComputableInPolyTime.fst (encProd encWGraph encNames) encNat
  have hm := maximizers_polytime.comp hp
  exact (ComputableInPolyTime.listAppend encNat).comp
    ((ComputableInPolyTime.listTakeWithInput hm (ComputableInPolyTime.const 1)).prod hp.snd')

/-- Every intermediate order fits into the encoding of the vertex list. -/
@[fun_prop] theorem order_polytime : ComputableInPolyTime order encWGraph encNames := by
  have hg := ComputableInPolyTime.id' (encIn := encWGraph)
  exact ComputableInPolyTime.foldlWith (encA := encNat) (step := advance) hg hg.fst'
    (ComputableInPolyTime.const []) advance_polytime hg.fst'.polyBounded_length
    (fun G i _ => (fold_greedy G [] (G.1.take i) .nil).length_enc)

end MAP.Backend.WCut
