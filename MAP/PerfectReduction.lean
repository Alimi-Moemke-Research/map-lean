/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.PerfectLift
public import MAP.PerfectProjection
public import MAP.PerfectSize

/-!
# Reduction to a perfect free matching

Repeatedly split one unmatched vertex. The construction preserves both
budget predicates in both directions, including at the optimal budget.
It preserves simplicity and the number of blocks. The vertex and paid
label counts grow by factors of at most two and four respectively.
-/

@[expose] public section
namespace MAP.PerfectSplit
open Finset Cslib.Multigraph

variable {V F E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype F] (G : Network V F E) (v : V)

theorem instance_split (hi : G.IsInstance) (hv : (incidence G.free v).card = 0) :
    (split G v).IsInstance := by
  obtain ⟨R,hr,_⟩ := lift_integral G v hi.1 hv univ hi.2.2
  refine ⟨by rw [Fintype.card_option]; exact hi.1.trans (Nat.le_succ _),
    matching G v hi.2.1 hv,?_⟩
  intro S hs
  rw [inter_univ]
  exact (hr S hs).trans (Nat.add_le_add_left (card_le_card inter_subset_left) _)

theorem split_budgets (hi : G.IsInstance) (hv : (incidence G.free v).card = 0) :
    (∀ k : ℕ, (∃ Q, G.Feasible Q ∧ Q.card ≤ k) ↔
      ∃ R, (split G v).Feasible R ∧ R.card ≤ k) ∧
    (∀ B : ℝ, (∃ x, G.LPFeasible x ∧ (∑ e, x e) ≤ B) ↔
      ∃ y, (split G v).LPFeasible y ∧ (∑ d, y d) ≤ B) := by
  constructor
  · intro k
    constructor
    · rintro ⟨Q,hq,hb⟩
      obtain ⟨R,hr,hc⟩ := lift_integral G v hi.1 hv Q hq
      exact ⟨R,hr,hc.trans_le hb⟩
    · rintro ⟨R,hr,hb⟩
      obtain ⟨Q,hq,hc⟩ := project_integral G v hi.2.2 R hr
      exact ⟨Q,hq,hc.trans hb⟩
  · intro B
    constructor
    · rintro ⟨x,hx,hb⟩
      obtain ⟨y,hy,hc⟩ := lift_lp G v x hi.1 hv hx
      exact ⟨y,hy,hc.trans_le hb⟩
    · rintro ⟨y,hy,hb⟩
      obtain ⟨x,hx,hc⟩ := project_lp G v hi.2.2 y hy
      exact ⟨x,hx,hc.trans hb⟩

private theorem finish {V F E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype F] (G : Network V F E) (hi : G.IsInstance) :
    ∃ (W D L : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype D)
      (_ : Fintype L) (_ : DecidableEq L) (H : Network W D L),
      H.IsInstance ∧ (∀ w, (incidence H.free w).card = 1) ∧
      (Function.Injective (Sum.elim G.free G.paid) →
        Function.Injective (Sum.elim H.free H.paid)) ∧
      Fintype.card W ≤ Fintype.card V + (unmatched G).card ∧
      Fintype.card W + Fintype.card F = Fintype.card V + Fintype.card D ∧
      Fintype.card L ≤ potential G ∧
      (∀ k : ℕ, (∃ Q, G.Feasible Q ∧ Q.card ≤ k) ↔ ∃ R, H.Feasible R ∧ R.card ≤ k) ∧
      (∀ B : ℝ, (∃ x, G.LPFeasible x ∧ (∑ e, x e) ≤ B) ↔
        ∃ y, H.LPFeasible y ∧ (∑ d, y d) ≤ B) := by
  by_cases hu : (unmatched G).Nonempty
  · obtain ⟨u,hu⟩ := hu
    have hz : (incidence G.free u).card = 0 := (mem_filter.mp hu).2
    obtain ⟨W,D,L,fw,dw,fd,fl,dl,H,hh,hp,hs,hv,hf,hl,hk,hb⟩ :=
      finish (split G u) (instance_split G u hi hz)
    obtain ⟨hk',hb'⟩ := split_budgets G u hi hz
    refine ⟨W,D,L,fw,dw,fd,fl,dl,H,hh,hp,fun h => hs (simple G u h),?_,?_,?_,
      fun k => (hk' k).trans (hk k), fun B => (hb' B).trans (hb B)⟩
    · rw [Fintype.card_option] at hv
      have := fewer G u hz
      omega
    · rw [Fintype.card_option,Fintype.card_option] at hf
      omega
    · rwa [split_potential G u hz] at hl
  refine ⟨V,F,E,_,_,_,_,_,G,hi,?_,id,Nat.le_add_right ..,rfl,
    (potential_bounds G).1,fun _ => Iff.rfl,fun _ => Iff.rfl⟩
  intro w
  have hn : (incidence G.free w).card ≠ 0 :=
    fun h => hu ⟨w,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact le_antisymm (hi.2.1 w) (Nat.pos_of_ne_zero hn)
termination_by (unmatched G).card
decreasing_by exact fewer G u hz

/-- A perfect free matching with both optima preserved. The two budget
equivalences avoid any assumption that minimizers were supplied. -/
theorem perfect_reduction (hi : G.IsInstance) :
    ∃ (W D L : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype D)
      (_ : Fintype L) (_ : DecidableEq L) (H : Network W D L),
      H.IsInstance ∧ (∀ w, (incidence H.free w).card = 1) ∧
      (Function.Injective (Sum.elim G.free G.paid) →
        Function.Injective (Sum.elim H.free H.paid)) ∧
      Fintype.card W ≤ 2 * Fintype.card V ∧
      Fintype.card W + Fintype.card F = Fintype.card V + Fintype.card D ∧
      Fintype.card L ≤ 4 * Fintype.card E ∧
      (∀ k : ℕ, (∃ Q, G.Feasible Q ∧ Q.card ≤ k) ↔ ∃ R, H.Feasible R ∧ R.card ≤ k) ∧
      (∀ B : ℝ, (∃ x, G.LPFeasible x ∧ (∑ e, x e) ≤ B) ↔
        ∃ y, H.LPFeasible y ∧ (∑ d, y d) ≤ B) := by
  obtain ⟨W,D,L,fw,dw,fd,fl,dl,H,hh,hp,hs,hv,hf,hl,hk,hb⟩ := finish G hi
  refine ⟨W,D,L,fw,dw,fd,fl,dl,H,hh,hp,hs,?_,hf,hl.trans (potential_bounds G).2,hk,hb⟩
  have h := card_le_univ (unmatched G)
  omega

end MAP.PerfectSplit
