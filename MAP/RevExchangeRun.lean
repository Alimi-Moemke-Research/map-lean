/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.RevExchangeCertificate
public import FlexEndpoint

/-! # Sink certificates for the computed rows, flags and endpoint run -/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Backend.Separator MAP.Matching MAP.Flexibility MAP.RevExchange
open Cslib.Combinatorics.HamiltonianAndGallai

/-- The rows and separator returned by the saturation tests form a
sink of the assignment induced by the supplied near-perfect matching. -/
theorem chargeData_sink (G : Cslib.Complexity.Graph) (r : {i // i ∈ G.vertices})
    {M : Finset (Sym2 {i // i ∈ G.vertices})}
    (hc : G.induced.Connected) (hn : ¬ IsFactorCritical G.induced)
    (hM : IsEdgeMatching G.induced M)
    (hone : 2 * M.card + 1 = Fintype.card {i // i ∈ G.vertices}) (hm : r ∉ matchedFinset M) :
    Certificate G.induced M (decodeRows G (chargeData G r).1) (decodeNames G (chargeData G r).2) :=
  certify_charge (chargeData_spec G r hc hn hM hone hm) hM hone hm

/-- Exchange proves that one candidate passes the gain test. The solver
may choose any passing candidate. Its actual selected flag is certified
with the actual computed rows and separator. -/
theorem chooseFlag_sink {I : Type} [DecidableEq I] {vs : List ℕ}
    (edges : Finset I → List (ℕ × ℕ)) (label : I → ℕ)
    (root : {i // i ∈ vs}) (cs : Candidates)
    {P : Finset (Sym2 {i // i ∈ vs})} {S : Finset I}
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
    let D := decodeRows G (chargeRows G root)
    let F := decodeNames G (chargeF G root)
    ∃ j, chooseFlag G root cs = label j ∧ Step (flagGraph vs edges) P root S j D F ∧
      Certificate G.induced P D F := by
  obtain ⟨j,hj,step⟩ :=
    chooseFlag_step edges label root cs hmono hM hone hm hop hconn hn hcomplete hsound
  exact ⟨j,hj,step,certify_step step hM hone hm⟩

open MAP.Endpoint

set_option synthInstance.maxSize 512 in
/-- The actual list of endpoint flags ends a run with a sink and path
exchange at each nonterminal step, after transport to the endpoint graph. -/
theorem endpointFlags_sink (I : Input) (A : List ℕ) (h : Valid I)
    (hm : (network I h).FreeMatching)
    (hA : (decodeBlocks I A h).Nonempty) (hfull : (network I h).Feasible univ) :
    CertifiedRun (graph (network I h) (decodeBlocks I A h) hm (rowOrientation I h hm))
      (matching (network I h) (decodeBlocks I A h)) none ∅
      (selection I.2.1 (endpointFlags I A)) :=
  certify_run (endpointFlags_run I A h hm hA hfull) (matching_ok _ _ _ _)
    (matching_card _ _) (matching_misses_root _ _)

end MAP.Backend
