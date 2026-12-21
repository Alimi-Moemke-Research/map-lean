/- SPDX-License-Identifier: Apache-2.0 -/
module

public import WBound
public import MaxAdj
public import Pendant
public import WeightSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# A polynomial threshold test for nonnegative binary capacities

Run a maximum adjacency search at each contraction. The first two
entries in the reversed order form a pendant pair. If their separating
cut is too small, the state stays fixed and the test fails. Otherwise
contract them. The test succeeds exactly when the final order has at
most one vertex. The graph representation allows parallel rows and loops.
-/

@[expose] public section
namespace MAP.Backend.WCut

open Finset Cslib.Complexity Turing.MultiTapeTM

variable (G : WGraph) (k : ℕ)

def terminal (G : WGraph) : Bool := ((order G).drop 1).isEmpty

def phase (k : ℕ) (G : WGraph) : WGraph :=
  let t := (order G).headD 0
  let s := ((order G).drop 1).headD 0
  if terminal G then G
  else if k ≤ capacityList G.2 [t] then contract G t s else G

def testCut (G : WGraph) (k : ℕ) : Bool :=
  terminal ((phase k)^[G.1.length] G)

theorem greedy_invariant {P : List ℕ} (hg : Greedy G P) : Invariant G.2 G.1 P := by
  induction hg with
  | nil => exact Invariant.nil _ _
  | cons hq hn hm _ ih => exact ih.cons hq hn hm

theorem terminal_safe (ht : terminal G = true) : SafeAt G k := by
  intro S hs hp
  obtain ⟨x,hx⟩ := hs
  obtain ⟨y,hy,hy'⟩ := exists_of_ssubset hp
  have h1 := order_covers G (List.mem_toFinset.mp (hp.1 hx))
  have h2 := order_covers G (List.mem_toFinset.mp hy)
  unfold terminal at ht
  cases ho : order G with
  | nil => simp [ho] at h1
  | cons u us =>
    cases us with
    | nil =>
      simp only [ho,List.mem_singleton] at h1 h2
      exact False.elim (hy' ((h1.trans h2.symm) ▸ hx))
    | cons => simp [ho] at ht

theorem phase_fixed (ht : terminal G = true) : phase k G = G := by
  simp [phase,ht]

theorem testCut_aux (h : WellFormed G) (n : ℕ) (hn : G.1.length ≤ n) :
    terminal ((phase k)^[n] G) = true ↔ SafeAt G k := by
  induction n generalizing G with
  | zero =>
    have hv : G.1 = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ho : order G = [] := by
      have hh := (order_greedy G).subset
      rw [hv] at hh
      exact List.eq_nil_of_subset_nil hh
    have ht : terminal G = true := by simp [terminal,ho]
    exact iff_of_true ht (terminal_safe G k ht)
  | succ n ih =>
    by_cases ht : terminal G = true
    · rw [Function.iterate_fixed (phase_fixed G k ht)]
      exact iff_of_true ht (terminal_safe G k ht)
    obtain ⟨t,s,l,ho⟩ : ∃ t s l, order G = t::s::l := by
      cases he : order G with
      | nil => simp [terminal,he] at ht
      | cons t ts =>
        cases ts with
        | nil => simp [terminal,he] at ht
        | cons s l => exact ⟨t,s,l,rfl⟩
    have hg := order_greedy G
    have hc := order_covers G
    rw [ho] at hg hc
    cases hg with
    | cons hmem hnmem _ hp =>
      have hs := hp.subset List.mem_cons_self
      have hne : s ≠ t := fun hst => hnmem (hst ▸ List.mem_cons_self)
      have hd := (greedy_invariant G hp).pendant h hmem hnmem hc
      rw [safe_contract h hmem hs hne hd]
      by_cases ok : k ≤ capacity G.2 {t}
      · have step : phase k G = contract G t s := by simp [phase,ht,ho,ok]
        rw [Function.iterate_succ_apply,step,and_iff_right ok]
        exact ih _ (h.contract hs hne) (by
          have hlt : (contract G t s).1.length < G.1.length := contract_length_lt hmem
          omega)
      · have step : phase k G = G := by simp [phase,ht,ho,ok]
        rw [Function.iterate_fixed step]
        simp [ht,ok]

theorem testCut_spec (h : WellFormed G) : testCut G k = true ↔ SafeAt G k :=
  testCut_aux G k h _ le_rfl

theorem phase_bounded : Bounded G (phase k G) := by
  by_cases ht : terminal G = true
  · rw [phase_fixed G k ht]
    exact .refl G
  have hs : ((order G).drop 1).headD 0 ∈ G.1 := by
    apply order_subset G
    apply List.drop_subset (i := 1)
    unfold terminal at ht
    generalize (order G).drop 1 = xs at ht ⊢
    cases xs with
    | nil => simp at ht
    | cons => exact List.mem_cons_self
  unfold phase
  dsimp only
  rw [ite_eq_right ht]
  split
  · exact (Bounded.refl G).contract _ hs
  · exact .refl G

@[fun_prop] theorem terminal_polytime :
    ComputableInPolyTime terminal encWGraph encBool := by
  unfold terminal
  fun_prop

theorem phase_polytime :
    ComputableInPolyTime (fun x : ℕ × WGraph => phase x.1 x.2)
      (encProd encNat encWGraph) encWGraph := by
  unfold phase
  dsimp only
  fun_prop

@[fun_prop] theorem testCut_polytime :
    ComputableInPolyTime (fun x : WGraph × ℕ => testCut x.1 x.2)
      (encProd encWGraph encNat) encBool := by
  have g := ComputableInPolyTime.fst encWGraph encNat
  have k := ComputableInPolyTime.snd encWGraph encNat
  have n := (ComputableInPolyTime.length encNat (encL := encNames)).comp g.fst'
  have hg := g.polyBounded_length
  have b : PolyBounded (fun x => (encProd encWGraph encNat x).length)
      (fun x => envelope (encWGraph x.1).length) :=
    .add hg (.mul hg (.add (.mul (.const 2)
      (.add (.mul (.const 5) hg) (.const 2))) (.const 1)))
  have loop := ComputableInPolyTime.iterateWith (step := phase)
    k n g phase_polytime b
    (fun x i _ => (Bounded.iterate x.1 (phase x.2) (fun H => phase_bounded H x.2) i).length)
  exact terminal_polytime.comp loop

end MAP.Backend.WCut
