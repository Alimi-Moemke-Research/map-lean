/- SPDX-License-Identifier: Apache-2.0 -/
module

public import Incidence
public import MAP.Flexibility
public import MAP.RevExchangeCertificate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

/-!
# Computing a charge set and testing a flexibility operation

Start with the components induced by the exposable vertices. Remove the
row containing the root, compute the external neighbourhoods of the
remaining rows, and select a minimal separator subset by the saturation
tests. The graph and the name of the root suffice for the computation.
The near-perfect matching is used only in its correctness proof.

For a proposed change, test whether every selected vertex can be
exposed in the new graph. If the change only adds edges, all previously
exposable vertices remain exposable as well.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Separator MAP.Matching MAP.Gallai MAP.Flexibility MAP.Backend.Separator
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Complexity Turing.MultiTapeTM

variable (G : Cslib.Complexity.Graph)

/-- Components of the exposable set that avoid the root. -/
def chargeRows (r : ℕ) : List (List ℕ) :=
  (dComponents G).filter fun row => decide (r ∉ row)

/-- The selected subset of the Gallai–Edmonds separator. -/
def chargeF (r : ℕ) : List ℕ :=
  solveRows G (chargeRows G r) (aNames G)

/-- The component family and the selected vertices, in the original names. -/
def chargeData (r : ℕ) : List (List ℕ) × List ℕ :=
  (chargeRows G r, chargeF G r)

theorem chargeRows_unique (r : ℕ) : UniqueRows G (chargeRows G r) :=
  uniqueRows_of_componentRows G (dNames G) List.filter_sublist.subset

theorem chargeRows_nodup (r : ℕ) : (chargeRows G r).Nodup :=
  (componentRows_nodup G (dNames G)).filter _

theorem chargeF_nodup (r : ℕ) : (chargeF G r).Nodup :=
  solveRows_nodup G _ _

theorem chargeF_subset (r : ℕ) : chargeF G r ⊆ G.vertices :=
  fun _ h => ((mem_scopeNames G _).mp ((solveRows_sublist G _ _).subset h)).1

theorem decode_aNames : decodeNames G (aNames G) = gallaiA G.induced := by
  ext u
  exact (mem_decodeNames _ _).trans (mem_aNames G u)

variable (r : {i // i ∈ G.vertices})
    {M : Finset (Sym2 {i // i ∈ G.vertices})}

/-- The filter removes precisely the rows containing the root name. -/
theorem mem_chargeRows {K : Finset {i // i ∈ G.vertices}} :
    K ∈ decodeRows G (chargeRows G r) ↔
      K ∈ inducedCompFinsets G.induced (gallaiD G.induced) ∧ r ∉ K := by
  rw [← dComponents_spec,decodeRows,mem_image,mem_image]
  constructor
  · rintro ⟨row,hrow,rfl⟩
    obtain ⟨h,hr⟩ := List.mem_filter.mp (List.mem_toFinset.mp hrow)
    exact ⟨⟨row,List.mem_toFinset.mpr h,rfl⟩,
      fun hx => of_decide_eq_true hr ((mem_decodeNames G row).mp hx)⟩
  · rintro ⟨⟨row,hrow,rfl⟩,hr⟩
    exact ⟨row,List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_toFinset.mp hrow,decide_eq_true (fun h => hr ((mem_decodeNames _ _).mpr h))⟩),rfl⟩

/-- An exposable root belongs to exactly one row. -/
theorem chargeRows_spec (hr : r ∈ gallaiD G.induced) :
    let D := gallaiD G.induced
    decodeRows G (chargeRows G r) = (inducedCompFinsets G.induced D).erase
      (iterInducedNbh G.induced D D.card {r}) := by
  let D := gallaiD G.induced
  let R := iterInducedNbh G.induced D D.card {r}
  have hR : R ∈ inducedCompFinsets G.induced D := mem_image.mpr ⟨r,hr,rfl⟩
  have hrR : r ∈ R := subset_iterInducedNbh G.induced _ _ _ (mem_singleton_self _)
  ext K
  rw [mem_chargeRows,mem_erase]
  exact ⟨fun h => ⟨fun he => h.2 (he.symm ▸ hrR),h.1⟩,
    fun h => ⟨h.2,disjoint_right.mp (pairwise_components G.induced D h.2 hR h.1) hrR⟩⟩

/-- The bijection induced by the near-perfect matching counts the rows. -/
theorem chargeRows_count (hM : IsEdgeMatching G.induced M)
    (hone : 2 * M.card + 1 = Fintype.card {i // i ∈ G.vertices}) (hm : r ∉ matchedFinset M) :
    (decodeRows G (chargeRows G r)).card = (gallaiA G.induced).card := by
  have hr := (mem_gallaiD_iff G.induced r).mpr ⟨M,near_perfect_edge_max hM hone,hm⟩
  let D := gallaiD G.induced
  let R := iterInducedNbh G.induced D D.card {r}
  have hR : R ∈ inducedCompFinsets G.induced D := mem_image.mpr ⟨r,hr,rfl⟩
  have hrR : r ∈ R := subset_iterInducedNbh G.induced _ _ _ (mem_singleton_self _)
  obtain ⟨f,_⟩ := gallai_root_assignment hM hone hR hrR hm
  rw [chargeRows_spec G r hr]
  simpa only [Fintype.card_coe] using Fintype.card_congr f.symm

theorem chargeRows_neighbors {K : Finset {i // i ∈ G.vertices}}
    (hK : K ∈ decodeRows G (chargeRows G r)) :
    neighborhood G.induced K ⊆ gallaiA G.induced := by
  intro x hx
  obtain ⟨hx',v,hv,hxv⟩ := mem_neighborhood.mp hx
  exact exits G.induced ((mem_chargeRows G r).mp hK).1 hv hx' hxv.symm

theorem chargeRows_nonempty (hc : G.induced.Connected) {K : Finset {i // i ∈ G.vertices}}
    (hK : K ∈ decodeRows G (chargeRows G r)) :
    (neighborhood G.induced K).Nonempty := by
  obtain ⟨hcomp,hout⟩ := (mem_chargeRows G r).mp hK
  by_contra ht
  have hne := (mem_inducedCompFinsets_props G.induced _ hcomp).nonempty
  have heq := eq_univ_of_closed G.induced hc hne (by
    intro x hx y hadj
    by_contra hy
    exact ht ⟨y,mem_neighborhood.mpr ⟨hy,x,hx,hadj.symm⟩⟩)
  exact hout (heq.symm ▸ mem_univ _)

/-- The selected names and rows witness the full charge condition,
including the bijection with the confined components and the closure
of the charged region under the matching. -/
theorem chargeData_spec (hc : G.induced.Connected) (hn : ¬ IsFactorCritical G.induced)
    (hM : IsEdgeMatching G.induced M)
    (hone : 2 * M.card + 1 = Fintype.card {i // i ∈ G.vertices}) (hm : r ∉ matchedFinset M) :
    ChargeSet G.induced M r (decodeRows G (chargeData G r).1) (decodeNames G (chargeData G r).2) := by
  let D := decodeRows G (chargeRows G r)
  let F := decodeNames G (chargeF G r)
  have hD : D ⊆ inducedCompFinsets G.induced (gallaiD G.induced) :=
    fun _ hK => ((mem_chargeRows G r).mp hK).1
  have havoid (K) (hK : K ∈ D) := ((mem_chargeRows G r).mp hK).2
  have hcard := chargeRows_count G r hM hone hm
  have hN (K) (hK : K ∈ D) := chargeRows_nonempty G r hc hK
  obtain ⟨hF,hmin⟩ := solveRows_spec G _ _ (chargeRows_unique G r) rfl (decode_aNames G)
    (separator_nonempty G.induced hc hn hM hone) hcard.ge
    (fun _ hK => chargeRows_neighbors G r hK) hN
  have hh : confined D (neighborhood G.induced) F ⊆
      inducedCompFinsets G.induced (gallaiD G.induced) := (filter_subset _ _).trans hD
  obtain ⟨heq,hassign,hclosed⟩ := gallai_confined_assignment hM hone hm hh
    (fun K hK => havoid K (mem_filter.mp hK).1) hmin.large confined_exits
  exact ⟨hn,hD,havoid,hF,hmin,hcard,hN,heq,hassign,hclosed⟩

/-- An equivalent interface when the matching is specified by its coverage. -/
theorem charge_spec (hc : G.induced.Connected) (hn : ¬ IsFactorCritical G.induced)
    (hM : IsEdgeMatching G.induced M) (hcov : matchedFinset M = univ.erase r) :
    ChargeSet G.induced M r (decodeRows G (chargeRows G r)) (decodeNames G (chargeF G r)) := by
  apply chargeData_spec G r hc hn hM
  · rw [← matchedFinset_card_eq_two_mul hM,hcov,card_erase_add_one (mem_univ r),card_univ]
  · rw [hcov]
    exact notMem_erase _ _

/-- Test the selected vertices in a candidate graph. Undeclared names
are rejected, even when the candidate contains edges with those names. -/
def gainTest (xs : List ℕ) : Bool :=
  xs.all fun v => decide (v ∈ dNames G)

theorem gainTest_spec (xs : List ℕ) (hxs : xs ⊆ G.vertices) :
    gainTest G xs = true ↔ decodeNames G xs ⊆ gallaiD G.induced := by
  simp only [gainTest,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h v hv
    exact (mem_dNames G v).mp (h v.val ((mem_decodeNames _ _).mp hv))
  · intro h i hi
    let u : {i // i ∈ G.vertices} := ⟨i,hxs hi⟩
    exact (mem_dNames G u).mpr (h ((mem_decodeNames _ _).mpr hi))

/-- Select the separator in G and test its exposure in the proposed graph H. -/
def chargeGain (root : ℕ) (H : Cslib.Complexity.Graph) : Bool :=
  gainTest H (chargeF G root)

theorem chargeGain_spec (root : ℕ) (H : Cslib.Complexity.Graph) (hv : G.vertices ⊆ H.vertices) :
    chargeGain G root H = true ↔ decodeNames H (chargeF G root) ⊆ gallaiD H.induced :=
  gainTest_spec H _ (List.Subset.trans (chargeF_subset G root) hv)

/-- A replacement edge list preserves the declared vertex type. -/
theorem chargeGain_edges (root : ℕ) (es : List (ℕ × ℕ)) :
    chargeGain G root ⟨G.vertices,es⟩ = true ↔
      decodeNames G (chargeF G root) ⊆ gallaiD (Cslib.Complexity.Graph.mk G.vertices es).induced :=
  chargeGain_spec G root _ (fun _ h => h)

/-- For edge additions, this test checks the entire gain condition for
a flexibility step, including the vertices previously exposed. -/
theorem chargeGain_iff (es : List (ℕ × ℕ)) (hM : IsEdgeMatching G.induced M)
    (hone : 2 * M.card + 1 = Fintype.card {i // i ∈ G.vertices})
    (hle : G.induced ≤ (Cslib.Complexity.Graph.mk G.vertices es).induced) :
    chargeGain G r ⟨G.vertices,es⟩ = true ↔
      gallaiD G.induced ∪ decodeNames G (chargeF G r) ⊆
        gallaiD (Cslib.Complexity.Graph.mk G.vertices es).induced := by
  rw [chargeGain_edges]
  exact ⟨union_subset (gallaiD_mono_near hle hM hone),fun h => subset_union_right.trans h⟩

section Time

attribute [local fun_prop] dComponents_polytime

@[fun_prop] theorem chargeRows_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => chargeRows x.1 x.2)
      (encProd encGraph encNat) encRows := by
  unfold chargeRows
  fun_prop

@[fun_prop] theorem chargeF_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => chargeF x.1 x.2)
      (encProd encGraph encNat) encNames := by
  have hg := ComputableInPolyTime.fst encGraph encNat
  exact solveRows_polytime.comp
    (g := fun x : Cslib.Complexity.Graph × ℕ => ((x.1,chargeRows x.1 x.2),aNames x.1))
    ((hg.prod chargeRows_polytime).prod (aNames_polytime.comp hg))

@[fun_prop] theorem chargeData_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × ℕ => chargeData x.1 x.2)
      (encProd encGraph encNat) (encProd encRows encNames) :=
  chargeRows_polytime.prod chargeF_polytime

@[fun_prop] theorem gainTest_polytime :
    ComputableInPolyTime (fun x : Cslib.Complexity.Graph × List ℕ => gainTest x.1 x.2)
      (encProd encGraph encNames) encBool := by
  unfold gainTest
  fun_prop

@[fun_prop] theorem chargeGain_polytime :
    ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × Cslib.Complexity.Graph =>
      chargeGain x.1.1 x.1.2 x.2) (encProd (encProd encGraph encNat) encGraph) encBool := by
  have hp := ComputableInPolyTime.fst (encProd encGraph encNat) encGraph
  have hh := ComputableInPolyTime.snd (encProd encGraph encNat) encGraph
  exact gainTest_polytime.comp (hh.prod (chargeF_polytime.comp hp))

end Time

/-- Each candidate consists of a flag name and the graph obtained
by setting it. The graphs can be constructed independently. -/
abbrev Candidates := List (ℕ × Cslib.Complexity.Graph)

/-- All flags passing the test, in the supplied order. -/
def passingFlags (root : ℕ) (cs : Candidates) : List ℕ :=
  (cs.filter fun c => chargeGain G root c.2).map Prod.fst

/-- Select the first successful flag. The fallback is never used in
a nonterminal state with a complete list of candidates. -/
def chooseFlag (root : ℕ) (cs : Candidates) : ℕ :=
  (passingFlags G root cs).headD 0

theorem mem_passingFlags (root : ℕ) (cs : Candidates) (j : ℕ) :
    j ∈ passingFlags G root cs ↔
      ∃ H, (j,H) ∈ cs ∧ chargeGain G root H = true := by
  simp only [passingFlags,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨k,H⟩,⟨hk,hh⟩,rfl⟩
    exact ⟨H,hk,hh⟩
  · rintro ⟨H,h,hh⟩
    exact ⟨(j,H),⟨h,hh⟩,rfl⟩

theorem chooseFlag_spec (root : ℕ) (cs : Candidates) {j : ℕ} {H : Cslib.Complexity.Graph}
    (hj : (j,H) ∈ cs) (hpass : chargeGain G root H = true) :
    ∃ K, (chooseFlag G root cs,K) ∈ cs ∧ chargeGain G root K = true := by
  have hm := (mem_passingFlags G root cs j).mpr ⟨H,hj,hpass⟩
  apply (mem_passingFlags G root cs _).mp
  unfold chooseFlag
  generalize passingFlags G root cs = names at hm ⊢
  cases names <;> simp_all only [List.not_mem_nil,List.headD_cons,List.mem_cons_self]

abbrev encCandidates := encList (encProd encNat encGraph)

private theorem passing_polytime (test : Cslib.Complexity.Graph → ℕ → Cslib.Complexity.Graph → Bool)
    (htest : ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × Cslib.Complexity.Graph =>
      test x.1.1 x.1.2 x.2) (encProd (encProd encGraph encNat) encGraph) encBool) :
    ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × Candidates =>
      (x.2.filter fun c => test x.1.1 x.1.2 c.2).map Prod.fst)
      (encProd (encProd encGraph encNat) encCandidates) encNames := by
  have ht := htest.comp
    (g := fun x : ((Cslib.Complexity.Graph × ℕ) × Candidates) × (ℕ × Cslib.Complexity.Graph) =>
      (x.1.1,x.2.2))
    (encIn := encProd (encProd (encProd encGraph encNat) encCandidates) (encProd encNat encGraph))
    (by fun_prop)
  have hc := ComputableInPolyTime.snd (encProd encGraph encNat) encCandidates
  have hf := ComputableInPolyTime.filterWithInput
    (encA := encProd encNat encGraph) (encIn := encProd (encProd encGraph encNat) encCandidates)
    (list := fun x => x.2)
    (test := fun x c => test x.1.1 x.1.2 c.2) hc ht
  exact (ComputableInPolyTime.fst encNat encGraph).map.comp
    (g := fun x : (Cslib.Complexity.Graph × ℕ) × Candidates =>
      x.2.filter fun c => test x.1.1 x.1.2 c.2) hf

@[fun_prop] theorem passingFlags_polytime :
    ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × Candidates =>
      passingFlags x.1.1 x.1.2 x.2)
      (encProd (encProd encGraph encNat) encCandidates) encNames :=
  passing_polytime chargeGain chargeGain_polytime

@[fun_prop] theorem chooseFlag_polytime :
    ComputableInPolyTime (fun x : (Cslib.Complexity.Graph × ℕ) × Candidates =>
      chooseFlag x.1.1 x.1.2 x.2)
      (encProd (encProd encGraph encNat) encCandidates) encNat := by
  unfold chooseFlag
  fun_prop

section Step

variable {I : Type} [DecidableEq I] {vs : List ℕ}
    (edges : Finset I → List (ℕ × ℕ)) (label : I → ℕ)
    (root : {i // i ∈ vs}) (cs : Candidates)
    {P : Finset (Sym2 {i // i ∈ vs})} {S : Finset I}

/-- The vertex declaration is fixed while the edge list depends on the flags. -/
abbrev flagGraph (vs : List ℕ) (edges : Finset I → List (ℕ × ℕ)) (T : Finset I) :
    SimpleGraph {i // i ∈ vs} :=
  (Cslib.Complexity.Graph.mk vs (edges T)).induced

/-- At a failed factor-criticality test the computed separator admits
a successful single change. -/
theorem exists_passing_flag
    (hmono : Monotone (flagGraph vs edges))
    (hM : IsEdgeMatching (flagGraph vs edges S) P)
    (hone : 2 * P.card + 1 = Fintype.card {i // i ∈ vs})
    (hm : root ∉ matchedFinset P)
    (hop : SuppliesEdge (flagGraph vs edges) P root)
    {D : Finset (Finset {i // i ∈ vs})} {F : Finset {i // i ∈ vs}}
    (hc : ChargeSet (flagGraph vs edges S) P root D F) :
    ∃ j ∉ S, F ⊆ gallaiD (flagGraph vs edges (insert j S)) := by
  have cert := RevExchange.certify_charge hc hM hone hm
  obtain ⟨b,hb,u,z,hbu,hu,hbz,huz,hz,hout,hnew⟩ :=
    RevExchange.choose_exposure hM hone hc cert.exchange
  obtain ⟨j,hj⟩ := hop S D F hc b hb u z hbu hu hbz huz hz hout
  refine ⟨j,?_,hnew _ (hmono (subset_insert _ _)) hj⟩
  intro h
  rw [insert_eq_of_mem h] at hj
  exact huz hj

/-- Given the candidate graphs for all available one-flag changes, the
first successful name implements the abstract flexibility step, with
exactly the rows and separator returned by the algorithm. -/
theorem chooseFlag_step
    (hmono : Monotone (flagGraph vs edges))
    (hM : IsEdgeMatching (flagGraph vs edges S) P)
    (hone : 2 * P.card + 1 = Fintype.card {i // i ∈ vs})
    (hm : root ∉ matchedFinset P)
    (hop : SuppliesEdge (flagGraph vs edges) P root)
    (hconn : (flagGraph vs edges S).Connected)
    (hn : ¬ IsFactorCritical (flagGraph vs edges S))
    (hcomplete : ∀ j ∉ S, (label j,⟨vs,edges (insert j S)⟩) ∈ cs)
    (hsound : ∀ c ∈ cs, ∃ j, c = (label j,⟨vs,edges (insert j S)⟩)) :
    let G := Cslib.Complexity.Graph.mk vs (edges S)
    ∃ j, chooseFlag G root cs = label j ∧
      Step (flagGraph vs edges) P root S j
        (decodeRows G (chargeRows G root)) (decodeNames G (chargeF G root)) := by
  let J := Cslib.Complexity.Graph.mk vs (edges S)
  have hc := chargeData_spec J root hconn hn hM hone hm
  obtain ⟨j,hj,hpass⟩ := exists_passing_flag edges root hmono hM hone hm hop hc
  have hok := (chargeGain_edges J root (edges (insert j S))).mpr hpass
  obtain ⟨K,hK,hs⟩ := chooseFlag_spec J root cs (hcomplete j hj) hok
  obtain ⟨k,hk⟩ := hsound _ hK
  obtain ⟨hname,rfl⟩ := Prod.mk.inj hk
  have hgain := (chargeGain_iff J root (edges (insert k S)) hM hone
    (hmono (subset_insert k S))).mp hs
  refine ⟨k,hname,hc,?_,hgain⟩
  intro h
  have hsub := (chargeGain_edges J root (edges (insert k S))).mp hs
  rw [insert_eq_of_mem h] at hsub
  obtain ⟨v,hv⟩ := hc.minimal.nonempty
  exact disjoint_left.mp hc.fresh (hsub hv) hv

end Step

end MAP.Backend
