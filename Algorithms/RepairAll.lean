/- SPDX-License-Identifier: Apache-2.0 -/
module

public import RepairBackend
public import BlockBackend
public import MAP.Cost
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import Mathlib.Tactic.Linarith

/-!
# Complete repair on labelled input tables

Visit the flagged free rows and the free row of the root, if present,
in table order. After every step, list purchased keys in paid-table order.
Every intermediate encoding then fits within the encoding of the paid
key list, even when the input tables are malformed.
-/

@[expose] public section
namespace MAP.Backend

open Finset Cslib.Complexity Turing.MultiTapeTM

/-- Return selected keys in table order, ignoring undeclared keys. -/
def listedKeys (t : Table) (xs : List ℕ) : List ℕ :=
  (t.filter fun e => decide (e.1 ∈ xs)).map Prod.fst

theorem listedKeys_sublist (t : Table) (xs : List ℕ) :
    (listedKeys t xs).Sublist (t.map Prod.fst) :=
  List.filter_sublist.map _

@[simp] theorem selection_listedKeys (t : Table) (xs : List ℕ) :
    selection t (listedKeys t xs) = selection t xs := by
  ext e
  rw [mem_selection,mem_selection,listedKeys,List.mem_map]
  constructor
  · rintro ⟨d,hd,he⟩
    exact he ▸ of_decide_eq_true (List.mem_filter.mp hd).2
  · exact fun h => ⟨e.val,List.mem_filter.mpr ⟨e.property,decide_eq_true h⟩,rfl⟩

variable (I : Input) (xs flags : List ℕ) (root : ℕ)

/-- Block names use the first endpoint of each genuine free pair. -/
def repairRows : Table :=
  I.2.1.filter fun f => decide (f.1 ∈ flags ∨ f.2.1 = root)

/-- The current purchases always remain a sublist of the paid keys. -/
def repairUpdate (f : Row) : List ℕ :=
  listedKeys I.2.2 (repairStep I xs f)

/-- Repair all designated labels, processing each flagged root only once. -/
def repairAll : List ℕ :=
  (repairRows I flags root).foldl (repairUpdate I) (listedKeys I.2.2 xs)

private theorem repairFold_sublist (rows : Table) :
    (rows.foldl (repairUpdate I) (listedKeys I.2.2 xs)).Sublist (I.2.2.map Prod.fst) := by
  induction rows generalizing xs with
  | nil => exact listedKeys_sublist _ _
  | cons f fs ih => exact ih (repairStep I (listedKeys I.2.2 xs) f)

theorem repairAll_sublist :
    (repairAll I xs flags root).Sublist (I.2.2.map Prod.fst) :=
  repairFold_sublist I xs _

theorem repairAll_nodup (h : Valid I) :
    (repairAll I xs flags root).Nodup :=
  h.2.1.sublist (repairAll_sublist I xs flags root)

@[fun_prop] theorem listedKeys_polytime :
    ComputableInPolyTime (fun p : Table × List ℕ => listedKeys p.1 p.2)
      (encProd encTable encNames) encNames := by
  unfold listedKeys
  fun_prop

@[fun_prop] theorem repairRows_polytime :
    ComputableInPolyTime (fun p : (Input × List ℕ) × ℕ => repairRows p.1.1 p.1.2 p.2)
      (encProd (encProd encInput encNames) encNat) encTable := by
  unfold repairRows
  fun_prop

@[fun_prop] theorem repairUpdate_polytime :
    ComputableInPolyTime (fun p : (Input × List ℕ) × Row =>
      repairUpdate p.1.1 p.1.2 p.2) encRepair encNames :=
  listedKeys_polytime.comp
    (g := fun p : (Input × List ℕ) × Row => (p.1.1.2.2,repairStep p.1.1 p.1.2 p.2))
    (ComputableInPolyTime.prod (by fun_prop) repairStep_polytime)

abbrev RepairData := ((Input × List ℕ) × List ℕ) × ℕ
abbrev encRepairData := encProd (encProd (encProd encInput encNames) encNames) encNat

/-- The state bound holds on every prefix independently of input validity. -/
@[fun_prop] theorem repairAll_polytime :
    ComputableInPolyTime (fun p : RepairData => repairAll p.1.1.1 p.1.1.2 p.1.2 p.2)
      encRepairData encNames := by
  have hp : ComputableInPolyTime (fun p : RepairData => p.1.1.1)
      encRepairData encInput := by fun_prop
  have hrows : ComputableInPolyTime (fun p : RepairData => repairRows p.1.1.1 p.1.2 p.2)
      encRepairData encTable :=
    repairRows_polytime.comp (g := fun p : RepairData => ((p.1.1.1,p.1.2),p.2)) (by fun_prop)
  have hi : ComputableInPolyTime (fun p : RepairData => listedKeys p.1.1.1.2.2 p.1.1.2)
      encRepairData encNames :=
    listedKeys_polytime.comp (g := fun p : RepairData => (p.1.1.1.2.2,p.1.1.2)) (by fun_prop)
  have hm : ComputableInPolyTime (fun p : RepairData => p.1.1.1.2.2.map Prod.fst)
      encRepairData encNames := by fun_prop
  exact ComputableInPolyTime.foldlWith (encA := encRow) (step := repairUpdate)
    hp hrows hi repairUpdate_polytime hm.polyBounded_length
    (fun p i _ => length_encList_sublist encNat (repairFold_sublist p.1.1.1 p.1.1.2
      ((repairRows p.1.1.1 p.1.2 p.2).take i)))

/-- Label set of a list of free rows. -/
def freeRows (rows : Table) : Finset (Entry I.2.1) :=
  univ.filter fun f => f.val ∈ rows

/-- Labels discharged by the full pass. -/
def repairSet : Finset (Entry I.2.1) :=
  freeRows I (repairRows I flags root)

theorem mem_repairSet {f : Entry I.2.1} :
    f ∈ repairSet I flags root ↔ f ∈ selection I.2.1 flags ∨ f.val.2.1 = root := by
  simp [repairSet,freeRows,repairRows,f.property]

theorem repairSet_card_eq (h : Valid I) :
    (repairSet I flags root).card = (repairRows I flags root).length := by
  have hn : (repairRows I flags root).Nodup := (h.1.1.of_map Prod.fst).filter _
  have he : (repairSet I flags root).image Subtype.val = (repairRows I flags root).toFinset := by
    ext x
    rw [mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact (mem_filter.mp hf).2
    · intro hx
      exact ⟨⟨x,(List.mem_filter.mp hx).1⟩,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  rw [← card_image_of_injective _ Subtype.val_injective,he,List.toFinset_card_of_nodup hn]

/-- At most one extra free label has the specified root name. -/
theorem repairSet_card (h : Valid I) (hm : (network I h).FreeMatching) :
    (repairSet I flags root).card ≤ 1 + (selection I.2.1 flags).card := by
  let R := univ.filter fun f : Entry I.2.1 => f.val.2.1 = root
  have hR : R.card ≤ 1 := by
    refine card_le_one.mpr fun f hf g hg => ?_
    have he : (representative I h (.inl f)).val = (representative I h (.inl g)).val :=
      (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
    exact Sum.inl.inj (representative_injective I h hm he)
  have he : repairSet I flags root = R ∪ selection I.2.1 flags := by
    ext f
    rw [mem_repairSet,mem_union,mem_filter,and_iff_right (mem_univ _),or_comm]
  rw [he]
  exact (card_union_le ..).trans (Nat.add_le_add_right hR _)

theorem mem_repairSet_root (h : Valid I) (hm : (network I h).FreeMatching)
    (r : (network I h).Block) {f : Entry I.2.1} :
    f ∈ repairSet I flags (representative I h r).val ↔
      f ∈ selection I.2.1 flags ∨ r = .inl f := by
  rw [mem_repairSet]
  exact or_congr Iff.rfl ⟨fun he => (representative_injective I h hm (show
    (representative I h (.inl f)).val = (representative I h r).val from he)).symm,
    by rintro rfl; rfl⟩

private theorem repairFold_spec (h : Valid I) (hfull : (network I h).Feasible univ)
    (rows : Table) (hrows : rows ⊆ I.2.1)
    (hp : (network I h).Protected (selection I.2.2 xs) (freeRows I rows)) :
    selection I.2.2 xs ⊆ selection I.2.2 (rows.foldl (repairUpdate I) xs) ∧
    (selection I.2.2 (rows.foldl (repairUpdate I) xs)).card ≤
      (selection I.2.2 xs).card + rows.length ∧
    (network I h).Feasible (selection I.2.2 (rows.foldl (repairUpdate I) xs)) := by
  induction rows generalizing xs with
  | nil =>
    refine ⟨Subset.rfl,le_rfl,fun T ht => ?_⟩
    simpa [freeRows] using hp T ht
  | cons f fs ih =>
    let g : Entry I.2.1 := ⟨f,hrows List.mem_cons_self⟩
    have he : freeRows I (f :: fs) = insert g (freeRows I fs) := by
      ext k
      simp [freeRows,g,Subtype.ext_iff]
    rw [he] at hp
    obtain ⟨hsub,hc,hp'⟩ := repairStep_spec I xs h g hfull hp
    have hstep : selection I.2.2 (repairUpdate I xs f) =
        selection I.2.2 (repairStep I xs g.val) := selection_listedKeys _ _
    rw [← hstep] at hsub hc hp'
    have hfs : fs ⊆ I.2.1 := fun _ h => hrows (List.mem_cons_of_mem _ h)
    obtain ⟨hs,hc',hf⟩ := ih _ hfs hp'
    rw [List.foldl_cons,List.length_cons]
    exact ⟨hsub.trans hs, by omega,hf⟩

/-- The full pass preserves the initial purchases and restores feasibility.
The number of new labels is bounded by the number of designated rows. -/
theorem repairAll_spec (h : Valid I) (hfull : (network I h).Feasible univ)
    (hp : (network I h).Protected (selection I.2.2 xs) (repairSet I flags root)) :
    selection I.2.2 xs ⊆ selection I.2.2 (repairAll I xs flags root) ∧
    (selection I.2.2 (repairAll I xs flags root)).card ≤
      (selection I.2.2 xs).card + (repairSet I flags root).card ∧
    (network I h).Feasible (selection I.2.2 (repairAll I xs flags root)) := by
  have hp' : (network I h).Protected (selection I.2.2 (listedKeys I.2.2 xs))
      (freeRows I (repairRows I flags root)) := by
    rw [selection_listedKeys]
    exact hp
  have hres := repairFold_spec I _ h hfull _ List.filter_sublist.subset hp'
  rw [selection_listedKeys] at hres
  rw [repairSet_card_eq I flags root h]
  exact hres

/-- The arithmetic bound applies to the actual output list. The quantities
m and z can be supplied by the preceding block and ear computations. -/
theorem repairAll_goodOutput (h : Valid I) (hG : (network I h).IsInstance)
    (hp : (network I h).Protected (selection I.2.2 xs) (repairSet I flags root))
    {m z : ℕ}
    (copies : ∀ x : Entry I.2.2 → ℝ, (network I h).LPFeasible x →
      (z : ℝ) ≤ (∑ e, x e) - m + 1)
    (flex : ∀ x : Entry I.2.2 → ℝ, (network I h).LPFeasible x →
      ((selection I.2.1 flags).card : ℝ) ≤ (∑ e, x e) - m)
    (ears : 2 * (selection I.2.2 xs).card + 3 ≤ 3 * m + z) :
    (network I h).GoodOutput (selection I.2.2 (repairAll I xs flags root)) := by
  obtain ⟨_,hc,hfeas⟩ := repairAll_spec I xs flags root h hG.2.2 hp
  refine ⟨hfeas,?_⟩
  intro x hx
  have bound := combine_budgets (copies x hx) (flex x hx) ears (repairSet_card I flags root h hG.2.1)
  have hc' : ((selection I.2.2 (repairAll I xs flags root)).card : ℝ) ≤
      (((selection I.2.2 xs).card + (repairSet I flags root).card : ℕ) : ℝ) := by
    exact_mod_cast hc
  linarith only [hc',bound]

/-- An executable preparation result consists of purchases, flags,
and the vertex name representing the initial root. -/
abbrev Prepared := (List ℕ × List ℕ) × ℕ
abbrev encPrepared := encProd (encProd encNames encNames) encNat

/-- Compose a polynomial preparation stage with the verified repair pass. -/
theorem polySolver_of_preparation (prepare : Input → Prepared)
    (htime : ComputableInPolyTime prepare encInput encPrepared)
    (hprep : ∀ (I : Input) (h : Valid I), (network I h).IsInstance →
      let p := prepare I
      (network I h).Protected (selection I.2.2 p.1.1) (repairSet I p.1.2 p.2) ∧
      ∃ m z : ℕ,
        (∀ x : Entry I.2.2 → ℝ, (network I h).LPFeasible x →
          (z : ℝ) ≤ (∑ e, x e) - m + 1) ∧
        (∀ x : Entry I.2.2 → ℝ, (network I h).LPFeasible x →
          ((selection I.2.1 p.1.2).card : ℝ) ≤ (∑ e, x e) - m) ∧
        2 * (selection I.2.2 p.1.1).card + 3 ≤ 3 * m + z) :
    PolySolver (fun I => repairAll I (prepare I).1.1 (prepare I).1.2 (prepare I).2) := by
  constructor
  · exact repairAll_polytime.comp
      (g := fun I => (((I,(prepare I).1.1),(prepare I).1.2),(prepare I).2))
      (((ComputableInPolyTime.id'.prod htime.fst'.fst').prod htime.fst'.snd').prod htime.snd')
  · intro I h hG
    obtain ⟨hp,m,z,copies,flex,ears⟩ := hprep I h hG
    exact ⟨repairAll_nodup I _ _ _ h,fun _ hk => (repairAll_sublist I _ _ _).subset hk,
      repairAll_goodOutput I _ _ _ h hG hp copies flex ears⟩

end MAP.Backend
