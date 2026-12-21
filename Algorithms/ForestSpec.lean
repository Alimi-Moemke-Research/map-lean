/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ForestCompress
public import MAP.ForestLiftCore
public import MAP.ForestPaths
import CycleMatching
import RepairBackend

/-!
# Correctness of free path compression

A free component query determines whether two distinct terminal names
give the ends of the same path. Each such pair produces exactly one row.
The two inclusions retain the original vertex names and paid keys.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Forest Cslib.Multigraph

variable (I : Input) (h : Valid I)

theorem freeCount_spec (v : Vtx I) :
    freeCount I v.val = degree (network I h) v := by
  let rows := I.2.1.filter fun f => decide (v.val = f.2.1 ∨ v.val = f.2.2)
  have hn : rows.Nodup := (h.1.1.of_map Prod.fst).filter _
  have he : rows.toFinset = (incidence (network I h).free v).image Subtype.val := by
    ext r
    simp only [rows,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_image,mem_incidence]
    constructor
    · rintro ⟨hr,hv⟩
      exact ⟨⟨r,hr⟩,⟨(mem_endpoints h.1 _ _).mpr hv,(network I h).free_loopless _⟩,rfl⟩
    · rintro ⟨f,⟨hf,_⟩,rfl⟩
      exact ⟨f.property,(mem_endpoints h.1 f v).mp hf⟩
  change rows.length = _
  rw [← List.toFinset_card_of_nodup hn,he,card_image_of_injective _ Subtype.val_injective]
  rfl

theorem terminalNames_spec (v : Vtx I) :
    v.val ∈ terminalNames I ↔ v ∈ terminals (network I h) := by
  rw [mem_terminalNames,mem_terminals,freeCount_spec I h v]
  exact and_iff_right v.property

theorem vertexLift_terminal (v : Vtx (compress I)) :
    vertexLift I v ∈ terminals (network I h) :=
  (terminalNames_spec I h _).mp v.property

theorem vertexLift_spec (v : Vtx I) :
    (∃ w, vertexLift I w = v) ↔ v ∈ terminals (network I h) := by
  constructor
  · rintro ⟨w,rfl⟩
    exact vertexLift_terminal I h w
  exact fun hv => ⟨⟨v.val,(terminalNames_spec I h v).mpr hv⟩,rfl⟩

theorem paidLift_surjective (e : Entry I.2.2)
    (he : ∀ v ∈ (network I h).paid e, v ∈ terminals (network I h)) :
    ∃ f, paidLift I f = e := by
  let a : Vtx I := ⟨e.val.2.1,(h.2.2 _ e.property).1⟩
  let b : Vtx I := ⟨e.val.2.2,(h.2.2 _ e.property).2.1⟩
  have ha := (terminalNames_spec I h a).mpr (he a (Sym2.mem_mk_left ..))
  have hb := (terminalNames_spec I h b).mpr (he b (Sym2.mem_mk_right ..))
  refine ⟨⟨e.val,?_⟩,rfl⟩
  exact List.mem_filter.mpr ⟨e.property,decide_eq_true ⟨ha,hb⟩⟩

theorem freeInput_induced : (freeInput I).induced = graph (network I h) := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  change (freeInput I).toSimpleGraph.Adj u.val v.val ↔ _
  rw [Cslib.Complexity.Graph.toSimpleGraph_adj]
  simp only [freeInput,raw_rows_adj h.1]
  change u.val ≠ v.val ∧ (graph (network I h)).Adj u v ↔ _
  exact and_iff_right_of_imp fun ha he => ha.ne (Subtype.ext he)

theorem freeComponent_spec (v w : Vtx I) :
    w.val ∈ componentFrom (freeInput I) I.1 v.val ↔ (graph (network I h)).Reachable v w := by
  have he := componentFrom_reachable (freeInput I) v w
  rw [freeInput_induced I h] at he
  exact he

/-- The order on the two endpoints recovers the key from the unordered pair. -/
theorem compressed_free_inj :
    Function.Injective (network (compress I) (compress_valid I h)).free := by
  rintro ⟨f,hf⟩ ⟨g,hg⟩ he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (show f ∈ pathRows I from hf)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (show g ∈ pathRows I from hg)
  have he' := congrArg (Sym2.map Subtype.val) he
  change s(a,upperMate I a) = s(b,upperMate I b) at he'
  have hab : a = b := by
    rcases Sym2.eq_iff.mp he' with h | h
    · exact h.1
    have := (mem_pathStarts I).mp ha
    have := (mem_pathStarts I).mp hb
    omega
  exact Subtype.ext (congrArg (fun v => (v,v,upperMate I v)) hab)

private theorem free_pair_iff (a b : Vtx (compress I)) :
    (∃ f, (network (compress I) (compress_valid I h)).free f = s(a,b)) ↔
      (a.val ∈ pathStarts I ∧ upperMate I a.val = b.val) ∨
      (b.val ∈ pathStarts I ∧ upperMate I b.val = a.val) := by
  constructor
  · rintro ⟨⟨f,hf⟩,he⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (show f ∈ pathRows I from hf)
    have he' := congrArg (Sym2.map Subtype.val) he
    change s(v,upperMate I v) = s(a.val,b.val) at he'
    rcases Sym2.eq_iff.mp he' with ⟨rfl,hv'⟩ | ⟨rfl,hv'⟩
    · exact .inl ⟨hv,hv'⟩
    · exact .inr ⟨hv,hv'⟩
  · have row (v : ℕ) (hv : v ∈ pathStarts I) : (v,v,upperMate I v) ∈ (compress I).2.1 :=
      List.mem_map.mpr ⟨v,hv,rfl⟩
    rintro (⟨ha,he⟩ | ⟨hb,he⟩)
    · exact ⟨⟨_,row a.val ha⟩,Sym2.eq_iff.mpr (.inl ⟨rfl,Subtype.ext he⟩)⟩
    · exact ⟨⟨_,row b.val hb⟩,Sym2.eq_iff.mpr (.inr ⟨rfl,Subtype.ext he⟩)⟩

private theorem path_row_sound {a b : Vtx (compress I)}
    (ha : a.val ∈ pathStarts I) (he : upperMate I a.val = b.val) :
    (graph (network I h)).Reachable (vertexLift I a) (vertexLift I b) := by
  apply (freeComponent_spec I h _ _).mp
  rw [vertexLift_val,vertexLift_val,← he]
  exact ((mem_upperNames I).mp (upperMate_mem I ((mem_pathStarts I).mp ha).2)).2.2

variable (hf : PathForest (network I h))

include hf in
private theorem path_row_complete {a b : Vtx (compress I)}
    (hab : a.val < b.val)
    (hc : (graph (network I h)).Reachable (vertexLift I a) (vertexLift I b)) :
    a.val ∈ pathStarts I ∧ upperMate I a.val = b.val := by
  have hb : b.val ∈ upperNames I a.val :=
    (mem_upperNames I).mpr ⟨b.property,hab,(freeComponent_spec I h _ _).mpr hc⟩
  have hu (w : ℕ) (hw : w ∈ upperNames I a.val) : w = b.val := by
    obtain ⟨hw,hl,hc'⟩ := (mem_upperNames I).mp hw
    let c : Vtx (compress I) := ⟨w,hw⟩
    have he := unique_terminal _ hf.1 hf.2 (vertexLift_terminal I h a)
      (vertexLift_terminal I h c) (vertexLift_terminal I h b)
      (fun he => hl.ne (congrArg (fun v : Vtx I => v.val) he))
      (fun he => hab.ne (congrArg (fun v : Vtx I => v.val) he))
      ((freeComponent_spec I h _ _).mp hc') hc
    exact congrArg (fun v : Vtx I => v.val) he
  have he : upperMate I a.val = b.val := by
    unfold upperMate
    cases he : upperNames I a.val with
    | nil => simp [he] at hb
    | cons w ws => exact hu w (he ▸ List.mem_cons_self ..)
  exact ⟨(mem_pathStarts I).mpr ⟨a.property,by rwa [he]⟩,he⟩

include hf in
theorem compressed_pairs (a b : Vtx (compress I)) (hne : a ≠ b) :
    (∃ f, (network (compress I) (compress_valid I h)).free f = s(a,b)) ↔
      ∃ K ∈ parts (network I h), vertexLift I a ∈ K ∧ vertexLift I b ∈ K := by
  rw [free_pair_iff I h,same_part_iff]
  constructor
  · rintro (⟨ha,he⟩ | ⟨hb,he⟩)
    · exact path_row_sound I h ha he
    · exact (path_row_sound I h hb he).symm
  · intro hc
    rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun he => hne (Subtype.ext he)) with hl | hl
    · exact .inl (path_row_complete I h hf hl hc)
    · exact .inr (path_row_complete I h hf hl hc.symm)

include hf in
/-- The executable tables implement suppression of each free path. -/
theorem compress_spec :
    Compression (network I h) (network (compress I) (compress_valid I h))
      (vertexLift I) (paidLift I) :=
  ⟨vertexLift_spec I h,paidLift_map I h,paidLift_surjective I h,compressed_free_inj I h,
    compressed_pairs I h hf⟩

end MAP.Backend
