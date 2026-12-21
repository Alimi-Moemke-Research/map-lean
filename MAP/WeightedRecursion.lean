/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.WeightedContraction

/-!
# Reduction to networks without a proper three-edge split

Contraction at a split preserves the scaled cut inequalities and strictly
decreases the number of vertices. The support bound in the leaf hypothesis
is uniform up to an input size N. The full distribution has support at
most max 1 (|V| - 2) times this bound, even for networks with parallel edges.
-/

@[expose] public section
namespace MAP.Weighted

open Finset Cslib.Multigraph Cslib.WeightedCut MAP.Contraction MAP.EvenCuts

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E} {S : Finset V}
    {α : ℝ} {N B : ℕ}

structure Split (G : Network V F E) (S : Finset V) : Prop where
  left : 2 ≤ S.card
  right : 2 ≤ Sᶜ.card
  fixed : (edgeCut G.free S).card = 1
  paid : (edgeCut G.paid S).card = 2

def Leaf (G : Network V F E) : Prop := ∀ S, ¬ Split G S

def HasLaw (G : Network V F E) (α : ℝ) (B : ℕ) : Prop :=
  ∃ (I : Type) (s : Finset I) (μ : I → ℝ) (L : I → Finset E),
    s.card ≤ B ∧ Law G (fun _ => α) s μ L

def size (_G : Network V F E) : ℕ :=
  Fintype.card V + Fintype.card F + Fintype.card E

/-- Only instances without a proper split need a separate construction. -/
def LeafBound (α : ℝ) (N B : ℕ) : Prop :=
  ∀ (V F E : Type) [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V F E), size G ≤ N → HalfSafe G → Leaf G → HasLaw G α B

omit [DecidableEq E] in
theorem Split.nontrivial (h : Split G S) : IsNonTrivialCut S := by
  refine ⟨card_pos.mp (by have := h.left; omega),?_⟩
  intro he
  have hr := h.right
  simp [he] at hr

omit [DecidableEq E] in
theorem Split.compl (h : Split G S) : Split G Sᶜ :=
  ⟨h.right,by simpa using h.left,by rw [edgeCut_compl,h.fixed],by rw [edgeCut_compl,h.paid]⟩

omit [DecidableEq E] in
theorem Split.smaller (h : Split G S) : Fintype.card (Option S) < Fintype.card V := by
  rw [Fintype.card_option,Fintype.card_coe]
  have := h.right
  have := card_add_card_compl S
  omega

omit [DecidableEq E] in
theorem Split.size_le (h : Split G S) : size (G.contract (keep S)) ≤ size G := by
  exact Nat.add_le_add (Nat.add_le_add h.smaller.le (Fintype.card_subtype_le _))
    (Fintype.card_subtype_le _)

theorem HasLaw.mono {B' : ℕ} (h : HasLaw G α B) (hb : B ≤ B') : HasLaw G α B' := by
  obtain ⟨I,s,μ,L,hc,hl⟩ := h
  exact ⟨I,s,μ,L,hc.trans hb,hl⟩

/-- A distribution on each of the two loop-deleted contractions suffices
for a distribution on the parent. -/
theorem Split.combine {B' : ℕ} (h : Split G S)
    (hl : HasLaw (G.contract (keep S)) α B)
    (hr : HasLaw (G.contract (keep Sᶜ)) α B') : HasLaw G α (B + B') := by
  obtain ⟨I,s,μ,L,hs,hl⟩ := hl
  obtain ⟨J,t,ν,R,ht,hr⟩ := hr
  obtain ⟨a,b,_,he⟩ := card_eq_two.mp h.paid
  obtain ⟨u,m,hcard,hu⟩ := glue_law h.nontrivial h.fixed he
    (hl.lift (p := fun _ => α)) (hr.lift (p := fun _ => α))
  exact ⟨I × J,u,m,_,hcard.trans (Nat.add_le_add hs ht),hu⟩

omit [DecidableEq E] in
private theorem additive (h : Split G S) :
    max 1 (Fintype.card (Option S) - 2) + max 1 (Fintype.card (Option ↥(Sᶜ)) - 2) =
      max 1 (Fintype.card V - 2) := by
  simp only [Fintype.card_option,Fintype.card_coe]
  have := h.left
  have := h.right
  have := card_add_card_compl S
  omega

private theorem recurse (hbase : LeafBound α N B) (n : ℕ) :
    ∀ (V F E : Type) [Fintype V] [Fintype F] [Fintype E]
      [DecidableEq V] [DecidableEq E] (G : Network V F E),
      Fintype.card V = n → size G ≤ N → HalfSafe G →
      HasLaw G α (max 1 (Fintype.card V - 2) * B) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V F E _ _ _ _ _ G hn hN hs
    by_cases h : Leaf G
    · apply (hbase V F E G hN hs h).mono
      exact Nat.le_mul_of_pos_left _ (by omega)
    · unfold Leaf at h
      push Not at h
      obtain ⟨S,h⟩ := h
      have child (T : Finset V) (ht : Split G T) :
          HasLaw (G.contract (keep T)) α (max 1 (Fintype.card (Option T) - 2) * B) :=
        ih _ (ht.smaller.trans_eq hn) _ _ _ _ rfl (ht.size_le.trans hN)
          (hs.contract ht.compl.nontrivial.1)
      have hc := h.combine (child S h) (child Sᶜ h.compl)
      rw [← Nat.add_mul,additive h] at hc
      exact hc

/-- The full reduction, including a linear bound on the increase in
support size relative to the leaf construction. -/
theorem LeafBound.reduce (hbase : LeafBound α N B) (hN : size G ≤ N) (hs : HalfSafe G) :
    HasLaw G α (max 1 (Fintype.card V - 2) * B) :=
  recurse hbase _ V F E G rfl hN hs

theorem LeafBound.round (hbase : LeafBound (13 / 16) N B)
    (hN : size G ≤ N) (hs : HalfSafe G) (c : E → ℝ) {U : ℝ} (hU : 0 ≤ U) :
    ∃ P : Finset E, G.Feasible P ∧
      U + (∑ e ∈ P, c e) ≤ 13 / 8 * (U + (∑ e, c e) / 2) := by
  obtain ⟨I,s,μ,L,_,h⟩ := hbase.reduce hN hs
  obtain ⟨i,_,hf,hc⟩ := h.cost_bound c hU
  exact ⟨_,hf,hc⟩

end MAP.Weighted
