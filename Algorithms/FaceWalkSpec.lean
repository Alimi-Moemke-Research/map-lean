/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceWalk
public import FaceContactSpec
public import FaceRank
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Termination and correctness of the walk

The list stores only row normals. Each is the normal of a currently
tight constraint. Until the kernel is trivial, a step increases the
rank, even when the point stays fixed.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset

noncomputable def value (cost : Vec) (p : Point) : ℝ := (dot cost p.1 : ℝ) / p.2

structure Invariant (n : ℕ) (rows : Set Row) (s : State) : Prop where
  valid : Valid n rows s.1
  independent : Independent n s.2
  recorded : ∀ t ∈ s.2, ∃ r ∈ rows, r.1 = t ∧ slack r s.1 = 0

def Basic (n : ℕ) (rows : Set Row) (p : Point) : Prop :=
  ∀ y : Fin n → ℝ, (∀ r ∈ rows, slack r p = 0 →
    ∑ i : Fin n, (r.1.getD i.val 0 : ℝ) * y i = 0) → y = 0

variable {n K : ℕ} {rows : Set Row} {p : Point} {d cost : Vec}
    {sep : Point → Row} {s : State}

theorem advance_value (hp : Valid n rows p) (hc : cost.length = n)
    (hcost : dot cost d ≤ 0) {r : Row} (hr : r ∈ rows) (hd : dot r.1 d < 0) :
    value cost (advance p d r) ≤ value cost p := by
  let b := (dot r.1 d).natAbs
  have hb : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by unfold b; omega)
  have hp' : (0 : ℝ) < p.2 := by exact_mod_cast hp.2.1
  have he : dot cost (advance p d r).1 ≤ (b : ℤ) * dot cost p.1 := by
    rw [advance,dot_move _ _ _ _ _ (hc.trans hp.1.symm)]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hp.2.2 _ hr) hcost)
  have he' : (dot cost (advance p d r).1 : ℝ) ≤ (b : ℝ) * (dot cost p.1 : ℝ) :=
    by exact_mod_cast he
  unfold value
  change _ / ((b * p.2 : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul]
  exact (div_le_div_of_nonneg_right he' (mul_pos hb hp').le).trans_eq
    (mul_div_mul_left _ _ hb.ne')

variable (hsep : Separates n rows sep)
    (hs : ∀ r ∈ rows, Small n r.1 ∧ r.2.natAbs ≤ K)
    (hn : ∀ v : Point, Valid n rows v → ∀ i : Fin n, 0 ≤ v.1.getD i.val 0)
    (hc : cost.length = n) (hnc : ∀ z ∈ cost, 0 ≤ z)
include hsep hs hn hc hnc

theorem step_spec (h : Invariant n rows s) :
    (step sep K cost s = s ∧ Basic n rows s.1) ∨
    (Invariant n rows (step sep K cost s) ∧ value cost (step sep K cost s).1 ≤ value cost s.1 ∧
      (step sep K cost s).2.length = s.2.length + 1) := by
  let d := direction n cost s.2
  rcases direction_spec n cost s.2 hc hnc h.independent.width with
    ⟨he,hker⟩ | ⟨hl,hd,hcost,hstat⟩
  · left
    refine ⟨by simp [step,h.valid.1,he],?_⟩
    intro y hy
    refine hker y fun t ht => ?_
    obtain ⟨r,hr,rfl,hr'⟩ := h.recorded t ht
    exact hy r hr hr'
  · right
    let r := contact sep s.1 d
    obtain ⟨hr,hd',hv,hzero⟩ :=
      contact_spec h.valid hsep (fun t ht => (hs t ht).1) hn hl hd
    have hne : d.isEmpty = false := by
      obtain ⟨i,_⟩ := hd
      have hl' : 0 < d.length := hl.symm ▸ (Nat.zero_le _).trans_lt i.isLt
      exact Bool.eq_false_iff.mpr (fun z => hl'.ne' (List.isEmpty_iff_length_eq_zero.mp z))
    have hg : accepts n K d r = true := (accepts_iff ..).mpr ⟨hl,hs r hr⟩
    have he : step sep K cost s = (advance s.1 d r,r.1 :: s.2) := by
      unfold step
      rw [h.valid.1]
      change (if d.isEmpty then s else if accepts n K d r then _ else s) = _
      simp only [hne,Bool.false_eq_true,ite_false,hg,ite_true]
      rfl
    rw [he]
    refine ⟨⟨hv,.cons d h.independent (hs r hr).1.1 hd'.ne hstat,?_⟩,
      advance_value h.valid hc hcost hr hd',rfl⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact ⟨r,hr,rfl,hzero⟩
    obtain ⟨u,hu,hu',hz⟩ := h.recorded t ht'
    refine ⟨u,hu,hu',?_⟩
    change slack u (advance s.1 d r) = 0
    rw [advance,slack_move _ _ _ _ _ ((hs u hu).1.1.trans h.valid.1.symm),hz,
      hu',hstat t ht',mul_zero,mul_zero,add_zero]

private theorem iterate_spec (j : ℕ) (h : Invariant n rows s) (hcount : n ≤ s.2.length + j) :
    let t := (step sep K cost)^[j] s
    Valid n rows t.1 ∧ Basic n rows t.1 ∧ value cost t.1 ≤ value cost s.1 := by
  induction j generalizing s with
  | zero =>
    rcases step_spec hsep hs hn hc hnc h with ⟨_,hb⟩ | ⟨h',_,he⟩
    · exact ⟨h.valid,hb,le_rfl⟩
    have := h'.independent.length_le
    omega
  | succ j ih =>
    rcases step_spec hsep hs hn hc hnc h with ⟨he,hb⟩ | ⟨h',hv,he⟩
    · rw [Function.iterate_fixed he]
      exact ⟨h.valid,hb,le_rfl⟩
    rw [Function.iterate_succ_apply]
    obtain ⟨hf,hb,hle⟩ := ih h' (by omega)
    exact ⟨hf,hb,hle.trans hv⟩

theorem run_spec (hp : Valid n rows p) :
    Valid n rows (run sep K cost p) ∧ Basic n rows (run sep K cost p) ∧
    value cost (run sep K cost p) ≤ value cost p :=
  iterate_spec hsep hs hn hc hnc _ (s := (p,[]))
    ⟨hp,.nil,by simp⟩ (by simp [hp.1])

end MAP.Backend.Face
