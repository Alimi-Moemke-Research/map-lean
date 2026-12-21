/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.JoinDominantOdd
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Integral leaves of the odd-cut decomposition

When no tight odd cut has two vertices on each side, only singleton
rows can contribute to the rank. Every contributing singleton meets
at least two fractional labels. Counting both ends forces equality
at every singleton and every fractional label.
-/

@[expose] public section
noncomputable section
namespace MAP.Join

open Finset Cslib.Multigraph MAP.BasicPoint Submodule

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : E → Sym2 V) (T : Finset V) (x : E → ℝ)

namespace Leaf

def frac (v : V) := edgeCut G {v} ∩ fractional x

def active : Finset V := univ.filter (fun v =>
  v ∈ T ∧ (∑ e ∈ edgeCut G {v}, x e) = 1 ∧ (frac G x v).Nonempty)

@[simp] theorem mem_active (v : V) : v ∈ active G T x ↔
    v ∈ T ∧ (∑ e ∈ edgeCut G {v}, x e) = 1 ∧ (frac G x v).Nonempty := by
  simp [active]

def R (S : Finset V) := restrictedFrac x (row G S)

def W (A : Finset V) :=
  span ℝ (↑(A.image (fun v => R G x {v})) : Set (↥(fractional x) → ℝ))

theorem mem_W (A : Finset V) {v : V} (hv : v ∈ A) : R G x {v} ∈ W G x A := by
  classical
  exact subset_span (mem_image_of_mem (fun v => R G x {v}) hv)

theorem rank_le (hb : BoxSpans (row G) (rhs T) x) (A : Finset V)
    (hm : ∀ S ∈ tight (row G) (rhs T) x, R G x S ∈ W G x A) :
    (fractional x).card ≤ A.card := by
  classical
  have ht : W G x A = ⊤ := by
    unfold BoxSpans at hb
    apply top_unique
    rw [← hb]
    apply span_le.mpr
    rintro _ ⟨S,hS,rfl⟩
    exact hm S hS
  have hle : Module.finrank ℝ (W G x A) ≤ A.card :=
    (finrank_span_finset_le_card _).trans card_image_le
  rw [ht,finrank_top,Module.finrank_fintype_fun_eq_card,Fintype.card_coe] at hle
  exact hle

theorem tight_singleton (hT : T.card % 2 = 0) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hl : ∀ S, ¬ Split G T x S) (S : Finset V) (hs : S ∈ tight (row G) (rhs T) x) :
    R G x S = 0 ∨ ∃ v ∈ active G T x, R G x S = R G x {v} := by
  rw [mem_tight,row_sum,rhs] at hs
  have ho : (S ∩ T).card % 2 = 1 := by
    by_contra hn
    rw [ite_eq_right hn] at hs
    have h : 0 ≤ ∑ e ∈ edgeCut G S, x e := sum_nonneg fun e _ => (hx e).1
    linarith
  rw [ite_eq_left ho] at hs
  have hc := odd_compl T hT ho
  obtain ⟨v,hv,he⟩ : ∃ v ∈ T, edgeCut G S = edgeCut G {v} := by
    have sm (U : Finset V) (hu : (U ∩ T).card % 2 = 1) (hu' : U.card < 2) :
        ∃ v ∈ T, U = {v} := by
      have := card_le_card (inter_subset_left (s₁ := U) (s₂ := T))
      obtain ⟨v,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
      by_cases h : v ∈ T
      · exact ⟨v,h,rfl⟩
      simp [h] at hu
    by_cases h : 2 ≤ S.card
    · have h' : Sᶜ.card < 2 := lt_of_not_ge (fun h' => hl S ⟨ho,hs,h,h'⟩)
      obtain ⟨v,hv,he⟩ := sm Sᶜ hc h'
      exact ⟨v,hv,by rw [← he,edgeCut_compl]⟩
    obtain ⟨v,hv,he⟩ := sm S ho (lt_of_not_ge h)
    exact ⟨v,hv,by rw [he]⟩
  rw [he] at hs
  by_cases hn : (frac G x v).Nonempty
  · exact .inr ⟨v,(mem_active G T x v).mpr ⟨hv,hs,hn⟩,by
      funext e; simp only [R,restrictedFrac,row,he]⟩
  left
  funext e
  have ha : e.val ∉ edgeCut G {v} := fun h => hn ⟨e.val,mem_inter.mpr ⟨h,e.property⟩⟩
  simp [R,restrictedFrac,row,he,ha]

theorem active_rank (hT : T.card % 2 = 0) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hb : BoxSpans (row G) (rhs T) x) (hl : ∀ S, ¬ Split G T x S)
    (A : Finset V) (ha : ∀ v ∈ active G T x, R G x {v} ∈ W G x A) :
    (fractional x).card ≤ A.card := by
  apply rank_le G T x hb A
  intro S hs
  rcases tight_singleton G T x hT hx hl S hs with h|⟨v,hv,h⟩
  · rw [h]; exact zero_mem _
  rw [h]
  exact ha v hv

omit [Fintype E] in
private theorem pair_mass_le (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    {A : Finset E} {e f : E} (he : e ∈ A) (hf : f ∈ A) (hne : e ≠ f) :
    x e + x f ≤ ∑ i ∈ A, x i := by
  rw [← sum_pair hne]
  have hsub : ({e,f} : Finset E) ⊆ A := insert_subset he (singleton_subset_iff.mpr hf)
  exact sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hx i).1)

theorem pos_frac (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    {v : V} (hv : v ∈ active G T x) {e : E} (he : e ∈ edgeCut G {v}) (hp : 0 < x e) :
    e ∈ frac G x v := by
  obtain ⟨_,hs,f,hf⟩ := (mem_active G T x v).mp hv
  obtain ⟨hf,hff⟩ := mem_inter.mp hf
  refine mem_inter.mpr ⟨he,mem_fractional.mpr ⟨hp,?_⟩⟩
  by_cases h : e = f
  · rw [h]; exact (mem_fractional.mp hff).2
  have := pair_mass_le x hx he hf h
  linarith only [this,hs,(mem_fractional.mp hff).1]

theorem degree_ge (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    {v : V} (hv : v ∈ active G T x) : 2 ≤ (frac G x v).card := by
  obtain ⟨_,hs,hn⟩ := (mem_active G T x v).mp hv
  by_contra h
  have hp := card_pos.mpr hn
  obtain ⟨e,he⟩ := card_eq_one.mp (show (frac G x v).card = 1 by omega)
  have he' : e ∈ frac G x v := by simp [he]
  have hsum : ∑ i ∈ frac G x v, x i = ∑ i ∈ edgeCut G {v}, x i := by
    refine sum_subset inter_subset_left ?_
    intro i hi hn'
    exact le_antisymm (le_of_not_gt fun h' => hn' (pos_frac G T x hx hv hi h')) (hx i).1
  rw [he,sum_singleton,hs] at hsum
  exact (mem_fractional.mp (mem_inter.mp he').2).2.ne hsum

def ends (e : E) := (active G T x).filter (fun v => e ∈ edgeCut G {v})

theorem ends_subset {e : E} {u v : V} (he : G e = s(u,v)) :
    ends G T x e ⊆ {u,v} := by
  intro w hw
  have hh := (mem_filter.mp hw).2
  rw [EvenCuts.mem_cut_of_eq he] at hh
  simp only [mem_insert,mem_singleton] at hh ⊢
  grind

theorem ends_le (e : E) : (ends G T x e).card ≤ 2 := by
  obtain ⟨u,v,he⟩ : ∃ u v, G e = s(u,v) := by
    obtain ⟨u,v⟩ := G e
    exact ⟨u,v,rfl⟩
  exact (card_le_card (ends_subset G T x he)).trans ((card_insert_le _ _).trans (by simp))

theorem count_exact (hT : T.card % 2 = 0) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hb : BoxSpans (row G) (rhs T) x) (hl : ∀ S, ¬ Split G T x S) :
    (fractional x).card = (active G T x).card ∧
    (∀ v ∈ active G T x, (frac G x v).card = 2) ∧
    (∀ e ∈ fractional x, (ends G T x e).card = 2) := by
  let A := active G T x
  let B := fractional x
  have hcount : ∑ v ∈ A, (frac G x v).card = ∑ e ∈ B, (ends G T x e).card := by
    have h (v : V) : (frac G x v).card =
        ∑ e ∈ B, if e ∈ edgeCut G {v} then (1 : ℕ) else 0 := by
      rw [sum_boole,filter_mem_eq_inter,inter_comm]
      rfl
    simp_rw [h]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => by rw [sum_boole]; rfl
  have hlo (v : V) (hv : v ∈ A) := degree_ge G T x hx hv
  have hhi (e : E) (_he : e ∈ B) := ends_le G T x e
  have hl' : ∑ _v ∈ A, (2 : ℕ) ≤ ∑ v ∈ A, (frac G x v).card := sum_le_sum hlo
  have hh' : ∑ e ∈ B, (ends G T x e).card ≤ ∑ _e ∈ B, (2 : ℕ) := sum_le_sum hhi
  have hr : B.card ≤ A.card :=
    active_rank G T x hT hx hb hl A (fun _ hv => mem_W G x A hv)
  have he : ∑ _v ∈ A, (2 : ℕ) = ∑ _e ∈ B, (2 : ℕ) := by
    simp only [sum_const,smul_eq_mul] at hl' hh' ⊢
    omega
  refine ⟨?_,?_,?_⟩
  · change B.card = A.card
    simp only [sum_const,smul_eq_mul] at he
    omega
  · intro v hv
    exact ((sum_eq_sum_iff_of_le hlo).mp (by omega) v hv).symm
  · exact (sum_eq_sum_iff_of_le hhi).mp (by omega)

theorem other_active {v : V} {e : E} (he : e ∈ edgeCut G {v})
    (hn : (ends G T x e).card = 2) :
    ∃ u ∈ active G T x, u ≠ v ∧ G e = s(v,u) ∧ e ∈ edgeCut G {u} := by
  obtain ⟨w,hw,u,hu,he'⟩ := mem_edgeCut.mp he
  rw [mem_singleton] at hw
  subst w
  have hu' : u ≠ v := by simpa using hu
  have h : ends G T x e = {v,u} := eq_of_subset_of_card_le (ends_subset G T x he')
    (by rw [hn]; exact (card_insert_le _ _).trans (by simp))
  have hm : u ∈ ends G T x e := by simp [h]
  exact ⟨u,(mem_filter.mp hm).1,hu',he',(mem_filter.mp hm).2⟩

theorem rest_row (hT : T.card % 2 = 0) (hl : ∀ S, ¬ Split G T x S)
    {v : V} {U : Finset V} (hv : v ∈ U) (hu : 2 ≤ U.card)
    (ho : (U ∩ T).card % 2 = 1) (ht : ∑ e ∈ edgeCut G U, x e = 1) :
    R G x U ∈ W G x ((active G T x).erase v) := by
  have hc := odd_compl T hT ho
  have hsmall : Uᶜ.card < 2 := lt_of_not_ge (fun h => hl U ⟨ho,ht,hu,h⟩)
  have := card_le_card (inter_subset_left (s₁ := Uᶜ) (s₂ := T))
  obtain ⟨r,hr⟩ := card_eq_one.mp (show Uᶜ.card = 1 by omega)
  have hr' : r ∈ T := by
    by_contra hn
    simp [hr,hn] at hc
  have hne : r ≠ v := by
    intro he
    have hr'' : v ∈ Uᶜ := by simp [hr,he]
    exact mem_compl.mp hr'' hv
  have he : edgeCut G U = edgeCut G {r} := by rw [← hr,edgeCut_compl]
  rw [he] at ht
  by_cases hn : (frac G x r).Nonempty
  · have hm := mem_W G x ((active G T x).erase v)
      (mem_erase.mpr ⟨hne,(mem_active G T x r).mpr ⟨hr',ht,hn⟩⟩)
    have hre : R G x U = R G x {r} := by funext e; simp only [R,restrictedFrac,row,he]
    rw [hre]
    exact hm
  have hz : R G x U = 0 := by
    funext e
    have ha : e.val ∉ edgeCut G {r} := fun h => hn ⟨e.val,mem_inter.mpr ⟨h,e.property⟩⟩
    simp [R,restrictedFrac,row,he,ha]
  rw [hz]
  exact zero_mem _

omit [DecidableEq E] in
private theorem triple_cut {v u w : V} {e : E}
    (h : e ∈ edgeCut G {v,u,w}) :
    e ∈ edgeCut G {v} ∨ e ∈ edgeCut G {u} ∨ e ∈ edgeCut G {w} := by
  obtain ⟨a,ha,b,hb,he⟩ := mem_edgeCut.mp h
  simp only [mem_compl,mem_insert,mem_singleton] at ha hb
  simp only [EvenCuts.mem_cut_of_eq he,mem_singleton]
  grind

/-- Two distinct neighbors of v define a tight odd triple. Equality
of the cut sums forces an identity on the fractional columns. -/
theorem triple_row (hT : T.card % 2 = 0) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hs : Safe G T x) (hl : ∀ S, ¬ Split G T x S)
    {v u w : V} (hv : v ∈ active G T x) (hu : u ∈ active G T x)
    (hw : w ∈ active G T x) (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w)
    {e f : E} (hef : frac G x v = {e,f}) (he : G e = s(v,u)) (hf : G f = s(v,w)) :
    R G x {v} ∈ W G x ((active G T x).erase v) := by
  let U : Finset V := {v,u,w}
  obtain ⟨hvt,hvs,_⟩ := (mem_active G T x v).mp hv
  obtain ⟨hut,hus,_⟩ := (mem_active G T x u).mp hu
  obtain ⟨hwt,hws,_⟩ := (mem_active G T x w).mp hw
  have hsub : U ⊆ T := insert_subset hvt (insert_subset hut (singleton_subset_iff.mpr hwt))
  have hcard : U.card = 3 := by simp [U,huv.symm,hwv.symm,huw]
  have ho : (U ∩ T).card % 2 = 1 := by rw [inter_eq_left.mpr hsub,hcard]
  have hle (i : E) (_ : i ∈ univ) :
      row G U i * x i + row G {v} i * x i ≤ row G {u} i * x i + row G {w} i * x i := by
    rcases (hx i).1.eq_or_lt with h|h
    · simp [← h]
    have h1 : i ∈ edgeCut G {v} → i ∉ edgeCut G U ∧
        (i ∈ edgeCut G {u} ∨ i ∈ edgeCut G {w}) := by
      intro hi
      have hm := pos_frac G T x hx hv hi h
      rw [hef,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl
      · simp [U,EvenCuts.mem_cut_of_eq he,huv.symm]
      · simp [U,EvenCuts.mem_cut_of_eq hf,hwv.symm]
    have h2 : i ∈ edgeCut G U → i ∈ edgeCut G {v} ∨
        i ∈ edgeCut G {u} ∨ i ∈ edgeCut G {w} := triple_cut G
    unfold row
    split_ifs <;> first | linarith only [h] | grind
  have hsum := sum_le_sum hle
  simp only [sum_add_distrib,row_sum,hvs,hus,hws] at hsum
  have ht : ∑ i ∈ edgeCut G U, x i = 1 := by linarith only [hsum,hs U ho]
  have heq : R G x {v} = R G x {u} + R G x {w} - R G x U := by
    funext i
    have h := (sum_eq_sum_iff_of_le hle).mp
      (by simp only [sum_add_distrib,row_sum,hvs,hus,hws,ht]) i.val (mem_univ _)
    change row G {v} i.val = row G {u} i.val + row G {w} i.val - row G U i.val
    apply mul_right_cancel₀ (mem_fractional.mp i.property).1.ne'
    rw [sub_mul,add_mul]
    linarith only [h]
  rw [heq]
  exact sub_mem (add_mem (mem_W G x _ (mem_erase.mpr ⟨huv,hu⟩))
    (mem_W G x _ (mem_erase.mpr ⟨hwv,hw⟩)))
    (rest_row G T x hT hl (v := v) (by simp [U]) (by omega) ho ht)

/-- If the two labels have the same endpoints, their two singleton
rows agree. Otherwise the odd triple gives the required dependence. -/
theorem dependent (hT : T.card % 2 = 0) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hs : Safe G T x) (hl : ∀ S, ¬ Split G T x S)
    (hd : ∀ v ∈ active G T x, (frac G x v).card = 2)
    (hn : ∀ e ∈ fractional x, (ends G T x e).card = 2)
    {v : V} (hv : v ∈ active G T x) :
    R G x {v} ∈ W G x ((active G T x).erase v) := by
  obtain ⟨e,f,_,hef⟩ := card_eq_two.mp (hd v hv)
  have he : e ∈ frac G x v := by simp [hef]
  have hf : f ∈ frac G x v := by simp [hef]
  obtain ⟨he,he'⟩ := mem_inter.mp he
  obtain ⟨hf,hf'⟩ := mem_inter.mp hf
  obtain ⟨u,hu,huv,heu,heu'⟩ := other_active G T x he (hn e he')
  obtain ⟨w,hw,hwv,hfw,hfw'⟩ := other_active G T x hf (hn f hf')
  by_cases huw : u = w
  · subst w
    have hsub : frac G x v ⊆ frac G x u := by
      rw [hef]
      exact insert_subset (mem_inter.mpr ⟨heu',he'⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨hfw',hf'⟩))
    have hj := eq_of_subset_of_card_le hsub ((hd u hu).trans (hd v hv).symm).le
    have hrow : R G x {v} = R G x {u} := by
      funext i
      have hh := Finset.ext_iff.mp hj i.val
      simp only [frac,mem_inter,i.property,and_true] at hh
      simp only [R,restrictedFrac,row,hh]
    rw [hrow]
    exact mem_W G x _ (mem_erase.mpr ⟨huv,hu⟩)
  exact triple_row G T x hT hx hs hl hv hu hw huv hwv huw hef heu hfw

/-- A boxed basic point with no admissible split is integral. -/
theorem integral (hT : T.card % 2 = 0) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hs : Safe G T x) (hb : BoxSpans (row G) (rhs T) x)
    (hl : ∀ S, ¬ Split G T x S) (e : E) : x e = 0 ∨ x e = 1 := by
  rcases (hx e).1.eq_or_lt with h|h
  · exact .inl h.symm
  rcases (hx e).2.eq_or_lt with h'|h'
  · exact .inr h'
  have he := mem_fractional.mpr ⟨h,h'⟩
  obtain ⟨hc,hd,hn⟩ := count_exact G T x hT hx hb hl
  have hp := card_pos.mpr (show (fractional x).Nonempty from ⟨e,he⟩)
  obtain ⟨v,hv⟩ := card_pos.mp (hc ▸ hp : 0 < (active G T x).card)
  have hle : (fractional x).card ≤ ((active G T x).erase v).card := by
    refine active_rank G T x hT hx hb hl _ ?_
    intro u hu
    by_cases huv : u = v
    · subst u
      exact dependent G T x hT hx hs hl hd hn hv
    exact mem_W G x _ (mem_erase.mpr ⟨huv,hu⟩)
  rw [card_erase_of_mem hv] at hle
  omega

end Leaf

/-- A leaf needs only a one-point distribution. -/
theorem leaf (hT : T.card % 2 = 0) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (hs : Safe G T x) (hb : BoxSpans (row G) (rhs T) x)
    (hl : ∀ S, ¬ Split G T x S) : HasLaw G T x := by
  let J := univ.filter (fun e => x e = 1)
  have hj : Hit G T J := by
    intro S ho
    by_contra hn
    have hz : ∑ e ∈ edgeCut G S, x e = 0 := by
      apply sum_eq_zero
      intro e he
      rcases Leaf.integral G T x hT hx hs hb hl e with h|h
      · exact h
      exact (hn ⟨e,mem_inter.mpr ⟨he,mem_filter.mpr ⟨mem_univ _,h⟩⟩⟩).elim
    linarith only [hz,hs S ho]
  refine ⟨Unit,{()},fun _ => 1,fun _ => J,fun _ _ => zero_lt_one,by simp,
    fun _ _ => hj,?_⟩
  intro e
  rcases Leaf.integral G T x hT hx hs hb hl e with h|h <;> simp [J,h]

end MAP.Join
