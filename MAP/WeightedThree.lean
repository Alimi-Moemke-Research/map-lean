/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedArms

/-!
# Three-of-five coloring when no link joins special vertices

The missing sets on each arm are nested. A single color can reduce
every nonempty missing set at rows that have already received a hit.
A special row awaiting its last hit needs both missing colors, but
only one arm can make this request.
-/

@[expose] public section
namespace MAP.Weighted.Three
open Finset
open MAP.Weighted.Coloring (System hits On Special)

abbrev Colors := Finset (Fin 5)

variable {A E : Type} [DecidableEq E]

def Apart (H : System A E) : Prop :=
  ∀ a b, Special H a → Special H b → a ≠ b → Disjoint (H.row a) (H.row b)

def missing (H : System A E) (D : Finset E) (C : E → Colors) (a : A) : Colors :=
  univ.filter (fun k => ∀ f ∈ hits H D a, k ∉ C f)

structure Good (H : System A E) (D : Finset E) (C : E → Colors) : Prop where
  colors : ∀ e ∈ D, (C e).card = 3
  one : ∀ a, (hits H D a).card = 1 → (missing H D C a).card = 2
  two : ∀ a, (hits H D a).card = 2 → (missing H D C a).card ≤ 1
  three : ∀ a, 3 ≤ (hits H D a).card → missing H D C a = ∅
  done : ∀ a, Special H a → (hits H D a).card = 2 → missing H D C a = ∅

variable {H : System A E} {D : Finset E} {C : E → Colors}
    {a b : A} {e : E} {i : Bool} {P Q : Colors}

@[simp] theorem mem_missing {k : Fin 5} :
    k ∈ missing H D C a ↔ ∀ f ∈ hits H D a, k ∉ C f := by simp [missing]

theorem missing_zero (h : (hits H D a).card = 0) : missing H D C a = univ := by
  simp [missing,card_eq_zero.mp h]

private theorem arm_subset (hr : ∀ f ∈ D, H.rank f ≤ H.rank e)
    (ha : On H e i a) (hb : On H e i b)
    (hle : (hits H D a).card ≤ (hits H D b).card) :
    missing H D C b ⊆ missing H D C a := by
  have hsub : hits H D a ⊆ hits H D b := by
    rcases H.nested e D hr a b ha.1 hb.1 (ha.2.trans hb.2.symm) with h | h
    · exact h
    · exact (eq_of_subset_of_card_le h hle).symm.subset
  intro k hk
  exact mem_missing.mpr (fun f hf => mem_missing.mp hk f (hsub hf))

structure Plan (H : System A E) (D : Finset E) (C : E → Colors)
    (e : E) (i : Bool) (P : Colors) : Prop where
  card : P.card ≤ 2
  extra : 1 < P.card → ∃ a, On H e i a ∧ Special H a
  forced : ∀ a, On H e i a → (hits H D a).card = 2 → missing H D C a ⊆ P
  ordinary : ∀ a, On H e i a → (hits H D a).card = 1 → (missing H D C a \ P).card ≤ 1
  special : ∀ a, On H e i a → Special H a → (hits H D a).card = 1 → missing H D C a ⊆ P

private theorem Good.plan (h : Good H D C) (hr : ∀ f ∈ D, H.rank f ≤ H.rank e) (i : Bool) :
    ∃ P, Plan H D C e i P := by
  by_cases hs : ∃ a, On H e i a ∧ Special H a ∧ (hits H D a).card = 1
  · obtain ⟨a,ha,hs,h1⟩ := hs
    refine ⟨missing H D C a,(h.one a h1).le,fun _ => ⟨a,ha,hs⟩,?_,?_,?_⟩
    · exact fun b hb h2 => arm_subset hr ha hb (by omega)
    · intro b hb h1'
      rw [sdiff_eq_empty_iff_subset.mpr (arm_subset hr ha hb (by omega)),card_empty]
      decide
    · exact fun b hb _ h1' => arm_subset hr ha hb (by omega)
  have he (P : Colors) (hc : P.card ≤ 1)
      (hf : ∀ a, On H e i a → (hits H D a).card = 2 → missing H D C a ⊆ P)
      (ho : ∀ a, On H e i a → (hits H D a).card = 1 → (missing H D C a \ P).card ≤ 1) :
      ∃ Q, Plan H D C e i Q :=
    ⟨P,hc.trans (by decide),fun hn => (hn.not_ge hc).elim,hf,ho,
      fun a ha hs' h1 => (hs ⟨a,ha,hs',h1⟩).elim⟩
  have hsmall (a : A) (ha : On H e i a) (h1 : (hits H D a).card = 1) (k : Fin 5)
      (hk : k ∈ missing H D C a) : (missing H D C a \ {k}).card ≤ 1 := by
    rw [card_sdiff,h.one a h1,inter_eq_left.mpr (singleton_subset_iff.mpr hk),card_singleton]
  by_cases h2 : ∃ a, On H e i a ∧ (hits H D a).card = 2 ∧ (missing H D C a).Nonempty
  · obtain ⟨a,ha,h2,hn⟩ := h2
    have hc : (missing H D C a).card = 1 :=
      le_antisymm (h.two a h2) (card_pos.mpr hn)
    obtain ⟨k,hk⟩ := card_eq_one.mp hc
    apply he {k} (by simp)
    · intro b hb h2'
      rw [← hk]
      exact arm_subset hr ha hb (by omega)
    · intro b hb h1
      exact hsmall b hb h1 k (arm_subset hr hb ha (by omega) (by simp [hk]))
  have hf (P : Colors) (a : A) (ha : On H e i a) (ha2 : (hits H D a).card = 2) :
      missing H D C a ⊆ P :=
    fun k hk => (h2 ⟨a,ha,ha2,k,hk⟩).elim
  by_cases h1 : ∃ a, On H e i a ∧ (hits H D a).card = 1
  · obtain ⟨a,ha,h1⟩ := h1
    obtain ⟨k,hk⟩ := card_pos.mp (show 0 < (missing H D C a).card by rw [h.one a h1]; decide)
    apply he {k} (by simp) (hf _)
    intro b hb h1'
    exact hsmall b hb h1' k (arm_subset hr hb ha (by omega) hk)
  · exact he ∅ (by simp) (hf _) (fun a ha h1' => (h1 ⟨a,ha,h1'⟩).elim)

structure Choice (H : System A E) (D : Finset E) (C : E → Colors)
    (e : E) (P : Colors) : Prop where
  card : P.card = 3
  forced : ∀ a, e ∈ H.row a → (hits H D a).card = 2 → missing H D C a ⊆ P
  ordinary : ∀ a, e ∈ H.row a → (hits H D a).card = 1 → (missing H D C a \ P).card ≤ 1
  special : ∀ a, e ∈ H.row a → Special H a → (hits H D a).card = 1 → missing H D C a ⊆ P

theorem Good.choose (h : Good H D C) (hs : Apart H) (hr : ∀ f ∈ D, H.rank f ≤ H.rank e) :
    ∃ R, Choice H D C e R := by
  obtain ⟨P,hp⟩ := h.plan hr false
  obtain ⟨Q,hq⟩ := h.plan hr true
  have hsum : (P ∪ Q).card ≤ 3 := by
    apply (card_union_le _ _).trans
    have := hp.card
    have := hq.card
    by_contra hn
    obtain ⟨a,ha,ha'⟩ := hp.extra (by omega)
    obtain ⟨b,hb,hb'⟩ := hq.extra (by omega)
    have hne : a ≠ b := by
      rintro rfl
      exact Bool.false_ne_true (ha.2.symm.trans hb.2)
    exact disjoint_left.mp (hs a b ha' hb' hne) ha.1 hb.1
  obtain ⟨R,hr',_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) hsum (by simp)
  have hpr : P ⊆ R := subset_union_left.trans hr'
  have hqr : Q ⊆ R := subset_union_right.trans hr'
  refine ⟨R,hc,?_,?_,?_⟩
  · intro a ha h2
    cases hi : H.arm e a
    · exact (hp.forced a ⟨ha,hi⟩ h2).trans hpr
    · exact (hq.forced a ⟨ha,hi⟩ h2).trans hqr
  · intro a ha h1
    cases hi : H.arm e a
    · exact (card_le_card (sdiff_subset_sdiff_right _ hpr)).trans (hp.ordinary a ⟨ha,hi⟩ h1)
    · exact (card_le_card (sdiff_subset_sdiff_right _ hqr)).trans (hq.ordinary a ⟨ha,hi⟩ h1)
  · intro a ha hs h1
    cases hi : H.arm e a
    · exact (hp.special a ⟨ha,hi⟩ hs h1).trans hpr
    · exact (hq.special a ⟨ha,hi⟩ hs h1).trans hqr

private def add (C : E → Colors) (e : E) (P : Colors) : E → Colors :=
  fun f => if f = e then P else C f

private theorem hit_card (he : e ∉ D) (ha : e ∈ H.row a) :
    (hits H (insert e D) a).card = (hits H D a).card + 1 := by
  rw [hits,inter_insert_of_mem ha,card_insert_of_notMem (by simp [he])]
  rfl

private theorem old_hits (ha : e ∉ H.row a) :
    hits H (insert e D) a = hits H D a := inter_insert_of_notMem ha

private theorem old_colors (he : e ∉ D) :
    missing H D (add C e P) a = missing H D C a := by
  ext k
  rw [mem_missing,mem_missing]
  have h (f : E) (hf : f ∈ hits H D a) : add C e P f = C f := by
    have hn : f ≠ e := fun h => he (h ▸ (mem_inter.mp hf).2)
    simp [add,hn]
  exact ⟨fun h' f hf => h f hf ▸ h' f hf,fun h' f hf => by rw [h f hf]; exact h' f hf⟩

private theorem new_missing (he : e ∉ D) (ha : e ∈ H.row a) :
    missing H (insert e D) (add C e P) a = missing H D C a \ P := by
  rw [← old_colors (C := C) (P := P) (a := a) (H := H) he]
  ext k
  simp only [mem_missing,mem_sdiff,hits,inter_insert_of_mem ha,forall_mem_insert]
  rw [and_comm]
  simp [add]

private theorem old_missing (he : e ∉ D) (ha : e ∉ H.row a) :
    missing H (insert e D) (add C e P) a = missing H D C a := by
  rw [← old_colors (C := C) (P := P) (a := a) (H := H) he]
  simp only [missing,old_hits ha]

private theorem Good.step (h : Good H D C) (he : e ∉ D) (hc : Choice H D C e P) :
    Good H (insert e D) (add C e P) := by
  constructor
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · simpa [add] using hc.card
    · have hne : f ≠ e := fun heq => he (heq ▸ hf)
      simpa [add,hne] using h.colors f hf
  · intro a h1
    by_cases ha : e ∈ H.row a
    · rw [hit_card he ha] at h1
      rw [new_missing he ha,missing_zero (by omega),card_sdiff,inter_univ,card_fin,hc.card]
    · rw [old_hits ha] at h1
      rw [old_missing he ha,h.one a h1]
  · intro a h2
    by_cases ha : e ∈ H.row a
    · rw [hit_card he ha] at h2
      rw [new_missing he ha]
      exact hc.ordinary a ha (by omega)
    · rw [old_hits ha] at h2
      rw [old_missing he ha]
      exact h.two a h2
  · intro a h3
    by_cases ha : e ∈ H.row a
    · rw [hit_card he ha] at h3
      rw [new_missing he ha,sdiff_eq_empty_iff_subset]
      by_cases h2 : (hits H D a).card = 2
      · exact hc.forced a ha h2
      · rw [h.three a (by omega)]
        exact empty_subset _
    · rw [old_hits ha] at h3
      rw [old_missing he ha,h.three a h3]
  · intro a hs h2
    by_cases ha : e ∈ H.row a
    · rw [hit_card he ha] at h2
      rw [new_missing he ha,sdiff_eq_empty_iff_subset]
      exact hc.special a ha hs (by omega)
    · rw [old_hits ha] at h2
      rw [old_missing he ha,h.done a hs h2]

private theorem partial_coloring (H : System A E) (hs : Apart H) (D : Finset E) :
    ∃ C, Good H D C := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    by_cases h : D.Nonempty
    · obtain ⟨e,he,hmax⟩ := D.exists_max_image H.rank h
      obtain ⟨C,hC⟩ := ih (D.erase e) (erase_ssubset he)
      have hn := notMem_erase e D
      obtain ⟨P,hP⟩ := hC.choose hs (fun f hf => hmax f (mem_erase.mp hf).2)
      exact ⟨_,by simpa only [insert_erase he] using hC.step hn hP⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => ∅,by constructor <;> simp [hits]⟩

/-- Each label receives three colors and each row sees all five colors. -/
theorem color [Fintype E] (H : System A E) (hs : Apart H) :
    ∃ C : E → Colors, (∀ e, (C e).card = 3) ∧
      ∀ a (k : Fin 5), ∃ e ∈ H.row a, k ∈ C e := by
  obtain ⟨C,h⟩ := partial_coloring H hs univ
  refine ⟨C,fun e => h.colors e (mem_univ _),?_⟩
  intro a k
  have hh : hits H univ a = H.row a := inter_univ _
  have hempty : missing H univ C a = ∅ := by
    by_cases hs : (H.row a).card = 2
    · exact h.done a hs (by rwa [hh])
    · have := H.enough a
      exact h.three a (by rw [hh]; omega)
  by_contra hn
  have hk : k ∈ missing H univ C a :=
    mem_missing.mpr (fun f hf hk => hn ⟨f,hh ▸ hf,hk⟩)
  rw [hempty] at hk
  exact notMem_empty _ hk

end MAP.Weighted.Three
