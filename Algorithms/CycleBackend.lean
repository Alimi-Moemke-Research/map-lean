/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CycleMatching
public import MAP.FirstCycle
public import EndpointBackend
public import RepairBackend
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Extracting the first alternating cycle

Find the component of the prescribed edge in the union of the free
matching and the computed matching. Its block names form the initial
active set. Select one paid label per matching edge in this component,
giving the prescribed row priority among parallel labels.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Matching Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (I : Input) (r : Row)

/-- The graph used to compute the alternating component. -/
abbrev cycleGraph : Cslib.Complexity.Graph :=
  ⟨I.1,I.2.1.map Prod.snd ++ cyclePairs I r⟩

def cycleNames : List ℕ := componentFrom (cycleGraph I r) I.1 r.2.1

def cycleBlocks : List ℕ :=
  (blockGraph I).vertices.filter fun i => decide (i ∈ cycleNames I r)

def parallelKeys (u v : ℕ) : List ℕ :=
  ((r :: I.2.2).filter fun d => decide ((d.2.1 = u ∧ d.2.2 = v) ∨
    (d.2.1 = v ∧ d.2.2 = u))).map Prod.fst

def cycleKeys : List ℕ :=
  (I.2.2.filter fun d => decide (
    ((d.2.1,d.2.2) ∈ cyclePairs I r ∨ (d.2.2,d.2.1) ∈ cyclePairs I r) ∧
    (d.2.1 ∈ cycleNames I r ∨ d.2.2 ∈ cycleNames I r) ∧
    d.1 = (parallelKeys I r d.2.1 d.2.2).headD 0)).map Prod.fst

theorem cycleBlocks_sublist : (cycleBlocks I r).Sublist (blockGraph I).vertices :=
  List.filter_sublist

theorem cycleKeys_sublist : (cycleKeys I r).Sublist (I.2.2.map Prod.fst) :=
  List.filter_sublist.map _

theorem cycleKeys_nodup (h : Valid I) : (cycleKeys I r).Nodup :=
  h.2.1.sublist (cycleKeys_sublist I r)

@[fun_prop] theorem cycleGraph_polytime :
    ComputableInPolyTime (fun x : Input × Row => cycleGraph x.1 x.2)
      encCycleInput encGraph := by
  unfold cycleGraph
  fun_prop

@[fun_prop] theorem cycleNames_polytime :
    ComputableInPolyTime (fun x : Input × Row => cycleNames x.1 x.2)
      encCycleInput encNames := by
  exact componentFrom_polytime.comp
    (g := fun x : Input × Row => ((cycleGraph x.1 x.2,x.1.1),x.2.2.1)) (by fun_prop)

@[fun_prop] theorem cycleBlocks_polytime :
    ComputableInPolyTime (fun x : Input × Row => cycleBlocks x.1 x.2)
      encCycleInput encNames := by
  unfold cycleBlocks
  fun_prop

@[fun_prop] theorem parallelKeys_polytime :
    ComputableInPolyTime (fun x : (Input × Row) × (ℕ × ℕ) =>
      parallelKeys x.1.1 x.1.2 x.2.1 x.2.2)
      (encProd encCycleInput (encProd encNat encNat)) encNames := by
  unfold parallelKeys
  fun_prop

@[fun_prop] theorem cycleKeys_polytime :
    ComputableInPolyTime (fun x : Input × Row => cycleKeys x.1 x.2)
      encCycleInput encNames := by
  unfold cycleKeys
  apply (ComputableInPolyTime.fst encNat (encProd encNat encNat)).map.comp
  have hp := ComputableInPolyTime.fst encCycleInput encRow
  have hd := ComputableInPolyTime.snd encCycleInput encRow
  have hm := cyclePairs_polytime.comp hp
  have hn := cycleNames_polytime.comp hp
  have hk := (ComputableInPolyTime.headD (encA := encNat) 0).comp
    (parallelKeys_polytime.comp (hp.prod hd.snd'))
  have ht := (ComputableInPolyTime.fst encInput encRow).snd'.snd'
  apply ComputableInPolyTime.filterWithInput ht
  apply ComputableInPolyTime.decide_and
  · exact ComputableInPolyTime.decide_or (ComputableInPolyTime.decide_mem hm hd.snd')
      (ComputableInPolyTime.decide_mem hm (hd.snd'.snd'.prod hd.snd'.fst'))
  · apply ComputableInPolyTime.decide_and
    · exact ComputableInPolyTime.decide_or (ComputableInPolyTime.decide_mem hn hd.snd'.fst')
        (ComputableInPolyTime.decide_mem hn hd.snd'.snd')
    · exact ComputableInPolyTime.decide_eq' hd.fst' hk

variable (h : Valid I) (hm : (network I h).FreeMatching) (e : Entry I.2.2)

theorem cycleGraph_induced :
    (cycleGraph I e.val).induced = (network I h).cycleGraph (cycleMatch I h e) := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  change (cycleGraph I e.val).toSimpleGraph.Adj u.val v.val ↔
    u ≠ v ∧ ((∃ f, (network I h).free f = s(u,v)) ∨ s(u,v) ∈ cycleMatch I h e)
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [cycleGraph,List.mem_append]
  rw [or_or_or_comm,raw_rows_adj h.1,mem_cycleMatch]
  exact and_congr Subtype.val_injective.ne_iff Iff.rfl

theorem mem_cycleNames (v : Vtx I) :
    v.val ∈ cycleNames I e.val ↔
      v ∈ (network I h).cyclePart (cycleMatch I h e) (paidLeft I h e) := by
  rw [Network.mem_cyclePart,← cycleGraph_induced]
  exact componentFrom_reachable (cycleGraph I e.val) (paidLeft I h e) v

include hm in
theorem cycleBlocks_spec :
    decodeBlocks I (cycleBlocks I e.val) h =
      ((network I h).cyclePart (cycleMatch I h e) (paidLeft I h e)).image
        ((network I h).blockOf hm) := by
  ext b
  rw [mem_decodeBlocks,cycleBlocks,List.mem_filter,decide_eq_true_eq,
    and_iff_right ((mem_blockGraph_vertices I h hm _).mpr ⟨b,rfl⟩),mem_cycleNames]
  exact (Network.block_mem_cycle_image (G := network I h) (v := representative I h b)
    (N := cycleMatch I h e) (x := paidLeft I h e) hm).symm.trans (by
      rw [blockOf_representative])

private theorem parallelKeys_swap (u v : ℕ) :
    parallelKeys I r u v = parallelKeys I r v u := by
  unfold parallelKeys
  congr 2
  funext d
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq,or_comm]

private theorem parallelKeys_same {a b : Entry I.2.2}
    (hab : (network I h).paid a = (network I h).paid b) :
    parallelKeys I e.val a.val.2.1 a.val.2.2 = parallelKeys I e.val b.val.2.1 b.val.2.2 := by
  have he := congrArg (Sym2.map Subtype.val) hab
  rw [map_paid,map_paid,Sym2.eq_iff] at he
  rcases he with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [hl,hr]
  · rw [hl,hr,parallelKeys_swap]

private theorem first_parallel (a : Entry I.2.2) :
    ∃ b : Entry I.2.2, (network I h).paid b = (network I h).paid a ∧
      b.val.1 = (parallelKeys I e.val a.val.2.1 a.val.2.2).headD 0 := by
  let L := parallelKeys I e.val a.val.2.1 a.val.2.2
  have ha : a.val.1 ∈ L := List.mem_map.mpr ⟨a.val,List.mem_filter.mpr
    ⟨List.mem_cons_of_mem _ a.property,decide_eq_true (.inl ⟨rfl,rfl⟩)⟩,rfl⟩
  have hf : L.headD 0 ∈ L := by
    cases he : L with
    | nil => simp [he] at ha
    | cons => exact List.mem_cons_self
  obtain ⟨d,hd,hk⟩ := List.mem_map.mp hf
  obtain ⟨hd,hp⟩ := List.mem_filter.mp hd
  have hm : d ∈ I.2.2 := (List.mem_cons.mp hd).elim (fun h => h.symm ▸ e.property) id
  refine ⟨⟨d,hm⟩,?_,hk⟩
  rw [paid_ends,paid_ends,Sym2.eq_iff]
  simp only [Subtype.ext_iff,paidLeft,paidRight]
  exact of_decide_eq_true hp

private theorem decode_paid_filter (q : Row → Bool) (a : Entry I.2.2) (hv : Valid I) :
    a ∈ selection I.2.2 ((I.2.2.filter q).map Prod.fst) ↔ q a.val = true := by
  rw [mem_selection,List.mem_map]
  constructor
  · rintro ⟨d,hd,hk⟩
    obtain ⟨hd,hq⟩ := List.mem_filter.mp hd
    have ha : (⟨d,hd⟩ : Entry I.2.2) = a := key_injective hv.2 hk
    exact (congrArg Subtype.val ha : d = a.val) ▸ hq
  · exact fun hq => ⟨a.val,List.mem_filter.mpr ⟨a.property,hq⟩,rfl⟩

private theorem lost_iff (a : Entry I.2.2) :
    (network I h).paid a ∈ lost (cycleMatch I h e)
        ((network I h).cyclePart (cycleMatch I h e) (paidLeft I h e)) ↔
      ((a.val.2.1,a.val.2.2) ∈ cyclePairs I e.val ∨ (a.val.2.2,a.val.2.1) ∈ cyclePairs I e.val) ∧
      (a.val.2.1 ∈ cycleNames I e.val ∨ a.val.2.2 ∈ cycleNames I e.val) := by
  rw [lost,mem_filter,paid_ends,mem_cycleMatch]
  refine and_congr Iff.rfl ?_
  simp only [Sym2.mem_iff,exists_or, and_or_left,exists_eq_right,← mem_cycleNames]
  rfl

theorem mem_cycleKeys (a : Entry I.2.2) :
    a ∈ selection I.2.2 (cycleKeys I e.val) ↔
      (network I h).paid a ∈ lost (cycleMatch I h e)
        ((network I h).cyclePart (cycleMatch I h e) (paidLeft I h e)) ∧
      a.val.1 = (parallelKeys I e.val a.val.2.1 a.val.2.2).headD 0 := by
  rw [cycleKeys,decode_paid_filter I _ a h,decide_eq_true_eq,lost_iff,and_assoc]

theorem cycleKeys_injective :
    Set.InjOn (network I h).paid (selection I.2.2 (cycleKeys I e.val) : Set (Entry I.2.2)) := by
  intro a ha b hb heq
  apply key_injective h.2
  have ha' := ((mem_cycleKeys I h e a).mp ha).2
  have hb' := ((mem_cycleKeys I h e b).mp hb).2
  exact ha'.trans ((congrArg (fun L : List ℕ => L.headD 0)
    (parallelKeys_same I h e heq)).trans hb'.symm)

theorem cycleKeys_image
    (hne : (network I h).blockOf hm (paidLeft I h e) ≠
      (network I h).blockOf hm (paidRight I h e))
    (hn : IsEdgeMatching (network I h).fullGraph (cycleMatch I h e)) :
    (selection I.2.2 (cycleKeys I e.val)).image (network I h).paid =
      lost (cycleMatch I h e) ((network I h).cyclePart (cycleMatch I h e) (paidLeft I h e)) := by
  ext a
  constructor
  · intro ha
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
    exact ((mem_cycleKeys I h e d).mp hd).1
  · intro ha
    obtain ⟨d,rfl⟩ := Network.cycle_paid_exists hm hn (paid_ends I h e) hne
      (paid_mem_cycleMatch I h e) ha
    obtain ⟨b,hb,hk⟩ := first_parallel I h e d
    refine mem_image.mpr ⟨b,(mem_cycleKeys I h e b).mpr ⟨hb.symm ▸ ha,?_⟩,hb⟩
    rw [parallelKeys_same I h e hb]
    exact hk

include h in
theorem prescribed_cycleKey : e ∈ selection I.2.2 (cycleKeys I e.val) := by
  rw [mem_cycleKeys I h e e]
  constructor
  · apply mem_filter.mpr
    refine ⟨paid_mem_cycleMatch I h e,paidLeft I h e,
      (Network.mem_cyclePart _ _).mpr .rfl,?_⟩
    exact Sym2.mem_mk_left ..
  · simp [parallelKeys]

/-- The selected labels protect the initial active blocks at a cost of
one label per block. The two prescribed blocks are both active. -/
theorem cycle_start
    (hfull : ∀ v, ∃ f, v ∈ (network I h).free f)
    (hne : (network I h).blockOf hm (paidLeft I h e) ≠
      (network I h).blockOf hm (paidRight I h e))
    (hallow : allowedTest (fullInput I) e.val.2.1 e.val.2.2 = true)
    (hperfect : Matchable (network I h).fullGraph univ) :
    let A := decodeBlocks I (cycleBlocks I e.val) h
    let P := selection I.2.2 (cycleKeys I e.val)
    (network I h).GoodOn hm A P ∅ ∧ P.card = A.card ∧
      (network I h).blockOf hm (paidLeft I h e) ∈ A ∧
      (network I h).blockOf hm (paidRight I h e) ∈ A ∧ e ∈ P := by
  obtain ⟨hn,hcov⟩ := cycleMatch_perfect I h e hallow hperfect
  obtain ⟨hgood,hsize⟩ := Network.cycle_labels_spec hm hfull hn hcov
    (cycleKeys_injective I h e) (cycleKeys_image I h hm e hne hn)
  dsimp only
  rw [cycleBlocks_spec I h hm e]
  have hx : paidLeft I h e ∈ (network I h).cyclePart (cycleMatch I h e) (paidLeft I h e) :=
    (Network.mem_cyclePart _ _).mpr .rfl
  have hy := Network.cycle_matched_closed hx (paid_mem_cycleMatch I h e)
    (show paidLeft I h e ∈ (network I h).paid e from Sym2.mem_mk_left ..)
    (show paidRight I h e ∈ (network I h).paid e from Sym2.mem_mk_right ..)
  exact ⟨hgood,hsize,mem_image_of_mem _ hx,mem_image_of_mem _ hy,prescribed_cycleKey I h e⟩

end MAP.Backend
