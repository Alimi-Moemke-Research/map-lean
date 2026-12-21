/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Cslib.Computability.Encoding.Basic
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.List
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import RevisedSolver
public import RevisedRounding
public import MAP.RevLowerBound
public import MAP.HalfBound
import Mathlib.Tactic.Linarith

/-!
# Matching augmentation relative to the cut LP

Free edges are mandatory. Each paid label costs one and can be bought once.
The graph-only algorithm competes with every feasible vector simultaneously.
The half-integral algorithm also reads the vector, given by two lists of labels.
Polynomial time refers to input bit length on a deterministic multitape machine.
-/

@[expose] public section
namespace MAPRegistry
open Finset Cslib.Encoding Turing.MultiTapeTM

/-- Fixed encodings and polynomial bounds on both time and space. -/
def Poly {α β : Type} (f : α → β) (a : α ↪ List Bool) (b : β ↪ List Bool) : Prop :=
  ∃ t s : ℕ → ℕ, Cslib.PolynomiallyBounded t ∧ Cslib.PolynomiallyBounded s ∧
    ComputableInTimeAndSpaceOfLength f a b t s

section Graph
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Labels with one endpoint on each side. Parallel labels count separately. -/
def cut (ends : E → Sym2 V) (S : Finset V) : Finset E :=
  {e | ∃ v ∈ S, ∃ w ∈ Sᶜ, ends e = s(v,w)}

/-- The degree in the loopless free graph. -/
def degree (free : F → Sym2 V) (v : V) : ℕ :=
  (univ.filter fun a => v ∈ free a ∧ ¬(free a).IsDiag).card

/-- Two-edge connectivity after purchasing P. -/
def safe (free : F → Sym2 V) (paid : E → Sym2 V) (P : Finset E) : Prop :=
  ∀ S : Finset V, S.Nonempty ∧ S ≠ univ → 2 ≤ (cut free S).card + (cut paid S ∩ P).card

/-- Feasibility in the boxed cut LP. Each free edge has capacity one. -/
def lp (free : F → Sym2 V) (paid : E → Sym2 V) (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ ∀ S : Finset V, S.Nonempty ∧ S ≠ univ →
    2 ≤ ((cut free S).card : ℝ) + ∑ e ∈ cut paid S, x e

/-- The matching may be empty. All links together must be feasible. -/
def instanceOK (free : F → Sym2 V) (paid : E → Sym2 V) : Prop :=
  2 ≤ Fintype.card V ∧ (∀ v, degree free v ≤ 1) ∧ safe free paid univ

/-- Values of a half-integral vector in the unit box. -/
def half (x : E → ℝ) : Prop := ∀ e, x e = 0 ∨ x e = 1/2 ∨ x e = 1
end Graph

/-- Each row gives the label and the two distinct endpoints. -/
abbrev Table := List (ℕ × ℕ × ℕ)
/-- The declared vertex names, free rows and paid rows, in that order. -/
abbrev Input := List ℕ × Table × Table
abbrev Entry (t : Table) := {e // e ∈ t}
abbrev names := encList encNat
abbrev tableCode := encList (encProd encNat (encProd encNat encNat))
abbrev graphCode := encProd names (encProd tableCode tableCode)

/-- Labels are distinct within each table. Repeated vertex names denote one vertex. -/
def validTable (vs : List ℕ) (t : Table) : Prop :=
  (t.map Prod.fst).Nodup ∧ ∀ e ∈ t, e.2.1 ∈ vs ∧ e.2.2 ∈ vs ∧ e.2.1 ≠ e.2.2

def valid (I : Input) := validTable I.1 I.2.1 ∧ validTable I.1 I.2.2

/-- Interpret a row as an undirected edge on the declared vertices. -/
def ends {vs : List ℕ} {t : Table} (h : validTable vs t) (e : Entry t) :
    Sym2 {v // v ∈ vs} :=
  s(⟨e.val.2.1,(h.2 _ e.property).1⟩,⟨e.val.2.2,(h.2 _ e.property).2.1⟩)

/-- The labels of the table selected by a list of keys. -/
def pick (t : Table) (xs : List ℕ) : Finset (Entry t) :=
  univ.filter (fun e => e.val.1 ∈ xs)

/-- Theorem 1.1. The input is the graph alone. Its free edges form a matching.
The same list of purchases competes with every feasible real vector. -/
theorem three_halves_polytime :
    ∃ solve : Input → List ℕ, Poly solve graphCode names ∧
      ∀ (I : Input) (h : valid I), instanceOK (ends h.1) (ends h.2) →
        (solve I).Nodup ∧ (∀ k ∈ solve I, k ∈ I.2.2.map Prod.fst) ∧
        safe (ends h.1) (ends h.2) (pick I.2.2 (solve I)) ∧
        ∀ x, lp (ends h.1) (ends h.2) x →
          2 * ((solve I).length : ℝ) ≤ 3 * ∑ e, x e := by
  exact ⟨MAP.Backend.solveMAP, MAP.Backend.three_halves_polytime.1.exists_bounds,
    MAP.Backend.three_halves_polytime.2⟩

/-- A loopless simple graph with a perfect free matching. -/
def simplePerfect {V F E : Type} [Fintype F] [DecidableEq V]
    (free : F → Sym2 V) (paid : E → Sym2 V) : Prop :=
  (∀ a, ¬ (free a).IsDiag) ∧ (∀ e, ¬ (paid e).IsDiag) ∧
  Function.Injective (Sum.elim free paid) ∧ ∀ v, degree free v = 1

/-- Theorem 1.2. Both optima are attained. The unique fractional optimum
has least positive common denominator 2^k. -/
theorem exact_family (k : ℕ) (hk : 2 ≤ k) :
    ∃ (V F E : Type) (_ : Fintype V) (_ : Fintype F) (_ : Fintype E)
      (_ : DecidableEq V) (_ : DecidableEq E) (free : F → Sym2 V) (paid : E → Sym2 V)
      (P : Finset E) (x : E → ℝ),
      Fintype.card V = 10 * k - 4 ∧ simplePerfect free paid ∧ instanceOK free paid ∧
      safe free paid P ∧ P.card = 7 * k - 3 ∧ (∀ Q, safe free paid Q → 7 * k - 3 ≤ Q.card) ∧
      lp free paid x ∧ (∑ e, x e) = 31 * (k : ℝ) / 6 - 19 / 9 + (-1 / 2) ^ k / 9 ∧
      (∀ y, lp free paid y → (∑ e, x e) ≤ ∑ e, y e) ∧
      (∀ y, lp free paid y → (∑ e, y e) = (∑ e, x e) → y = x) ∧
      IsLeast {d : ℕ | 0 < d ∧ ∀ e, ∃ z : ℤ, (d : ℝ) * x e = z} (2 ^ k) := by
  obtain ⟨hi,hs,hv,hp,hP,hc,hmin,hx,hval,hopt,hu,hd⟩ := MAP.Lower.Revised.exact_family hk
  let G := MAP.Lower.network k
  refine ⟨MAP.Lower.Vertex k, MAP.Lower.Free k, MAP.Lower.Paid k,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    G.free, G.paid, MAP.Lower.integralSet k, MAP.Lower.fractionalPoint k, hv,
    ⟨G.free_loopless,G.paid_loopless,hs,hp⟩, hi, hP, hc, hmin, hx, hval, ?_, ?_, hd⟩
  · intro y hy
    exact hval.trans_le (hopt y hy)
  · intro y hy he
    exact hu y hy (he.trans hval)

/-- Every factor below 42/31 fails on arbitrarily large simple instances
with a perfect free matching, even at an optimal LP vector. -/
theorem gap_witness (c : ℝ) (hc : c < 42/31) (n : ℕ) :
    ∃ (V F E : Type) (_ : Fintype V) (_ : Fintype F) (_ : Fintype E)
      (_ : DecidableEq V) (_ : DecidableEq E) (free : F → Sym2 V) (paid : E → Sym2 V)
      (x : E → ℝ), n ≤ Fintype.card V ∧ simplePerfect free paid ∧ instanceOK free paid ∧
      lp free paid x ∧ (∀ y, lp free paid y → (∑ e, x e) ≤ ∑ e, y e) ∧
      ∀ P, safe free paid P → c * (∑ e, x e) < P.card := by
  obtain ⟨k,hk,hv,hi,hs,hp,hx,hgap⟩ := MAP.Lower.Revised.gap_witness hc n
  let G := MAP.Lower.network k
  refine ⟨MAP.Lower.Vertex k, MAP.Lower.Free k, MAP.Lower.Paid k,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    G.free, G.paid, MAP.Lower.fractionalPoint k, hv,
    ⟨G.free_loopless,G.paid_loopless,hs,hp⟩, hi, hx, ?_, hgap⟩
  intro y hy
  exact (MAP.Lower.fractionalPoint_sum hk).trans_le (MAP.Lower.Revised.fractionalCost_le hk hy)

/-- Theorem 1.3. Two lists specify the links of value one and one half.
The mandatory edges can form any loopless multigraph. -/
theorem half_polytime :
    ∃ round : Input × List ℕ × List ℕ → List ℕ,
      Poly round (encProd graphCode (encProd names names)) names ∧
      ∀ (I : Input) (h : valid I) (O H : List ℕ) (x : Entry I.2.2 → ℝ),
        lp (ends h.1) (ends h.2) x → half x →
        pick I.2.2 O = univ.filter (fun e => x e = 1) →
        pick I.2.2 H = univ.filter (fun e => x e = 1/2) →
        let ys := round (I,O,H)
        let Q := pick I.2.2 ys
        ys.Nodup ∧ (∀ k ∈ ys, k ∈ I.2.2.map Prod.fst) ∧ safe (ends h.1) (ends h.2) Q ∧
        pick I.2.2 O ⊆ Q ∧ Q ⊆ pick I.2.2 O ∪ pick I.2.2 H ∧
        ys.length ≤ (pick I.2.2 O).card + 2 * (pick I.2.2 H).card / 3 ∧
        3 * (ys.length : ℝ) ≤ 4 * (∑ e, x e) - (pick I.2.2 O).card := by
  obtain ⟨ht,hround⟩ := MAP.Backend.RevisedRounding.half_polytime
  refine ⟨MAP.Backend.roundHalf,ht.exists_bounds,?_⟩
  intro I h O H x hl hh ho hh'
  have bound := hround I h O H x hl hh ho hh'
  dsimp only
  rw [ho,hh']
  exact bound

/-- Among matching augmentation instances admitting a half-integral optimum,
4/3 is the least uniform bound on the integrality gap. -/
theorem sharp_gap :
    IsLeast {c : ℝ | ∀ (V F E : Type) [Fintype V] [Fintype F] [Fintype E]
        [DecidableEq V] [DecidableEq E] (free : F → Sym2 V) (paid : E → Sym2 V),
      (∀ a, ¬ (free a).IsDiag) → (∀ e, ¬ (paid e).IsDiag) → instanceOK free paid →
      ∀ x, lp free paid x → half x →
      (∀ y, lp free paid y → (∑ e, x e) ≤ ∑ e, y e) →
      ∃ P, safe free paid P ∧ (P.card : ℝ) ≤ c * (∑ e, x e)} (4 / 3) := by
  constructor
  · intro V F E _ _ _ _ _ free paid hf he hi x hx hh hopt
    let : DecidableEq F := Classical.typeDecidableEq F
    let G : MAP.Network V F E := ⟨free,paid,hf,he⟩
    obtain ⟨Q,hq,hb⟩ := MAP.Half.four_thirds G x hx hh hopt
    refine ⟨Q,hq,?_⟩
    linarith only [hb x hx]
  · intro c hc
    apply MAP.Half.sharp_gap.2
    intro V F E _ _ _ _ _ _ G hi
    exact hc V F E G.free G.paid G.free_loopless G.paid_loopless hi

namespace Twins

/-- Lists of vertex identifiers and unordered edges written as pairs. -/
abbrev Data := List ℕ × List (ℕ × ℕ)
abbrev code := encProd (encList encNat) (encList (encProd encNat encNat))
abbrev Vert (X : Data) := {i // i ∈ X.1}

/-- Ignore repetitions, loops and edges to undeclared vertices. -/
def graph (X : Data) : SimpleGraph (Vert X) :=
  (SimpleGraph.fromRel fun a b => (a,b) ∈ X.2).induce {v | v ∈ X.1}

/-- The additional vertex count is encoded in unary. -/
def unaryCount : ℕ ↪ List Bool :=
  ⟨fun n => List.replicate n true, fun _ _ h => by simpa using congrArg List.length h⟩

/-- Starting at r, add paths with old ends (possibly equal) and distinct new
internal vertices. The indices are the covered set and number of even ears.
A closed ear of length two uses both copies of a doubled adjacency. -/
inductive Ears {V : Type} [DecidableEq V] (G : SimpleGraph V) (r : V) :
    Finset V → ℕ → Prop
  | start : Ears G r {r} 0
  | add {S : Finset V} {n : ℕ} {a b : V} {L : List V} (old : Ears G r S n)
      (ha : a ∈ S) (hb : b ∈ S) (path : (a :: (L ++ [b])).IsChain G.Adj)
      (fresh : Disjoint S L.toFinset) (distinct : L.Nodup) :
      Ears G r (S ∪ L.toFinset) (n + L.length % 2)

/-- Deleting any one vertex leaves a perfect matching. -/
def Critical {U : Type} [Fintype U] [DecidableEq U] (K : SimpleGraph U) : Prop :=
  letI : DecidableRel K.Adj := Classical.decRel _
  Nonempty U ∧ ∀ u : U, ∃ M : Finset (Sym2 U), M ⊆ K.edgeFinset ∧
    (∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ v, ¬ (v ∈ e ∧ v ∈ f)) ∧
    univ.filter (fun v => ∃ e ∈ M, v ∈ e) = univ.erase u

/-- Each fibre is a nonempty clique. Two different fibres are joined
completely if their originals are adjacent and have no edges otherwise. -/
def Expands {V U : Type} [Fintype U] [DecidableEq U]
    (G : SimpleGraph V) (K : SimpleGraph U) (π : U → V) : Prop :=
  Critical K ∧ Function.Surjective π ∧
    ∀ a b, K.Adj a b ↔ a ≠ b ∧ (π a = π b ∨ G.Adj (π a) (π b))

/-- Uniform bound for all nonnegative weights with every proper nonempty
cut of weight at least two. -/
def Budget {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  letI : DecidableRel G.Adj := Classical.decRel _
  k + 1 ≤ Fintype.card V ∧ ∀ w : G.edgeSet → ℝ, (∀ e, 0 ≤ w e) →
    (∀ S : Finset V, S.Nonempty ∧ S ≠ univ →
      2 ≤ ∑ e ∈ univ.filter (fun e : G.edgeSet => ∃ u ∈ S, ∃ v ∈ Sᶜ, e.val = s(u,v)), w e) →
    (k : ℝ) ≤ (∑ e, w e) - Fintype.card V + 1

end Twins
namespace Twins

open Cslib.Complexity

private def packed (X : Data) : Graph := ⟨X.1, X.2⟩
private def unpacked (J : Graph) : Data := (J.vertices, J.edges)

private theorem pair_time (A : Graph → (Graph × List ℕ) × ℕ)
    (ht : ComputableInPolyTime A encGraph
      (encProd (encProd encGraph (encList encNat)) encUnary)) :
    Poly (fun X => ((unpacked (A (packed X)).1.1, (A (packed X)).1.2), (A (packed X)).2))
      code (encProd (encProd code (encList encNat)) unaryCount) := by
  let L := encList encNat
  let E := encList (encProd encNat encNat)
  have hi : ComputableInPolyTime packed code encGraph :=
    encGraph_mk_polyTime (ComputableInPolyTime.fst L E) (ComputableInPolyTime.snd L E)
  have h := ht.comp hi
  exact (((encGraph_vertices_polyTime h.fst'.fst').prod
    (encGraph_edges_polyTime h.fst'.fst')).prod h.fst'.snd' |>.prod h.snd').exists_bounds

open Cslib.Combinatorics.HamiltonianAndGallai

private theorem critical_iff {U : Type} [Fintype U] [DecidableEq U]
    (K : SimpleGraph U) [d : DecidableRel K.Adj] :
    IsFactorCritical K ↔ Critical K := by
  rw [MAP.Matching.factorCritical_iff]
  unfold Critical
  rw [← Subsingleton.elim d (Classical.decRel K.Adj)]
  refine and_congr_right fun _ => forall_congr' fun u => exists_congr fun M => ?_
  exact and_assoc

private theorem budget_of {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [d : DecidableRel G.Adj] {k : ℕ} (h : MAP.Twins.Budget G k) :
    Budget G k := by
  unfold Budget
  rw [← Subsingleton.elim d (Classical.decRel G.Adj)]
  exact h

private theorem ears_iff {V : Type} [DecidableEq V] {G : SimpleGraph V} {r : V}
    {S : Finset V} {k : ℕ} : MAP.RevEar.Decomp G r S k ↔ Ears G r S k := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | add _ ha hb hp hf hn ih => exact .add ih ha hb hp hf hn
  · intro h
    induction h with
    | start => exact .start
    | add _ ha hb hp hf hn ih => exact .add ih ha hb hp hf hn

end Twins

namespace Twins

/-- Compute a minimum factor-critical true-twin expansion, its projection
and its copy count. For every root, the count is also the minimum number
of even ears after doubling the adjacencies. No weights are input. -/
theorem optimal_expansion_polytime :
    ∃ run : Data → (Data × List ℕ) × ℕ,
      Poly run code (encProd (encProd code (encList encNat)) unaryCount) ∧
      ∀ X, (graph X).Connected →
        let Y := (run X).1.1
        let names := (run X).1.2
        let k := (run X).2
        Y.1 = List.range names.length ∧
        (∃ π : Vert Y → Vert X, (∀ i, names[i.val]? = some (π i).val) ∧
          Expands (graph X) (graph Y) π) ∧
        Fintype.card (Vert Y) = Fintype.card (Vert X) + k ∧
        (∀ (U : Type) [Fintype U] [DecidableEq U] (K : SimpleGraph U) (π : U → Vert X),
          Expands (graph X) K π → Fintype.card (Vert Y) ≤ Fintype.card U) ∧
        (∀ r, IsLeast {j | Ears (graph X) r univ j} k) ∧ Budget (graph X) k := by
  let A (J : Cslib.Complexity.Graph) :=
    ((MAP.Backend.expansionGraph J, MAP.Backend.expansionNames J), MAP.Backend.descentCost J)
  obtain ⟨ht,hs⟩ := MAP.Backend.optimal_expansion_polytime
  refine ⟨_, pair_time A ht, ?_⟩
  intro X hx
  let J := packed X
  have conn : J.induced.Connected := hx
  obtain ⟨hc,hsur,hadj,hcard,hcost,hm,hl⟩ := hs J conn
  refine ⟨rfl,⟨MAP.Backend.expansionMap J conn,?_,(critical_iff (MAP.Backend.expansionGraph J).induced).mp hc,hsur,hadj⟩,
    hcard,?_,?_,budget_of J.induced hcost⟩
  · intro i
    change (MAP.Backend.expansionNames J)[i.val]? =
      some (MAP.Backend.nameAt (MAP.Backend.expansionNames J) i.val)
    have hi := (MAP.Backend.twinGraph_vertex J (MAP.Backend.expansionNames J)).mp i.property
    simp [MAP.Backend.nameAt,hi]
  · intro U _ _ K π h
    let : DecidableRel K.Adj := Classical.decRel _
    have hcK := (critical_iff K).mpr h.1
    have hu := Fintype.card_le_of_surjective π h.2.1
    have hb := hl (Fintype.card U - Fintype.card (Vert X))
      ⟨U,_,_,K,_,π,hcK,image_univ_of_surjective h.2.1,h.2.2,by
        rw [card_univ]
        change Fintype.card U ≤ Fintype.card (Vert X) + _
        omega⟩
    change Fintype.card {v // v ∈ (MAP.Backend.expansionGraph J).vertices} ≤ Fintype.card U
    rw [hcard]
    change Fintype.card (Vert X) + MAP.Backend.descentCost J ≤ Fintype.card U
    omega
  · intro r
    exact ⟨ears_iff.mp (hm r).1,fun j hj => (hm r).2 r j (ears_iff.mpr hj)⟩

end Twins

end MAPRegistry
