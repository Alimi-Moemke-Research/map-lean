/- SPDX-License-Identifier: Apache-2.0 -/
module

public import ChoosePair
public import LabelsBackend

/-!
# Theorem 1.1. A graph-only polynomial-time approximation for MAP

The only input to `solveMAP` is the graph with its free and paid tables.
Both the order of the contacts and the choices of internal parallel
labels are fixed by these tables. The same list of purchases is compared
with every feasible real vector.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.Endpoint
open Cslib.Complexity Turing.MultiTapeTM

def pickEar (I : Input) (A S : List ℕ) : EarState :=
  let t := choosePair I A S
  (visitedKeys (contactPath I A S t.1 t.2),earKeys I A S t.1 t.2)

theorem pickEar_polytime : EarTime pickEar := by
  have hp : ComputableInPolyTime (fun x : EndpointInput => x)
      encEndpointInput encEndpointInput := ComputableInPolyTime.id'
  have h := (visitedKeys_contactPath_polytime.prod earKeys_polytime).comp
    (g := fun x : EndpointInput => (x,choosePair x.1.1 x.1.2 x.2)) (hp.prod choosePair_polytime)
  exact h

theorem selection_map_keys {vs : List ℕ} {t : Table} (ht : ValidTable vs t)
    (xs : List (Entry t)) :
    selection t (xs.map (fun d => d.val.1)) = xs.toFinset := by
  ext e
  rw [mem_selection,List.mem_map,List.mem_toFinset]
  constructor
  · rintro ⟨d,hd,he⟩
    exact key_injective ht he ▸ hd
  exact fun h => ⟨e,h,rfl⟩

set_option synthInstance.maxSize 512

theorem pickEar_spec : EarSpec pickEar := by
  intro I h hi A S
  dsimp only [pickEar]
  intro ha hne hc
  obtain ⟨e,f,he,ht,hpay⟩ := choosePair_spec I A S h hi ha hne hc
  rw [he]
  obtain ⟨L,es,hp,_,hn,hr,hnd,hkeys⟩ := earKeys_spec I A S h hi.2.1 e f ht
  refine ⟨L,_,hn,hr,hnd,decode_visitedKeys I A h hi.2.1 L hp,?_,
    (visitedPayment_spec I A h hi L hp).mp hpay⟩
  rw [hkeys,selection_map_keys h.2]

/-- Deterministic matching augmentation on two tables of labelled edges. -/
def solveMAP : Input → List ℕ := solveWith pickEar

theorem solveMAP_spec : PolySolver solveMAP :=
  solveWith_spec pickEar pickEar_polytime pickEar_spec

/-- Theorem 1.1 with the cost expressed as the length of the returned list.
The running time applies to all inputs. Correctness requires a valid encoding,
a free matching, at least two vertices and feasibility of the full graph. -/
theorem three_halves_polytime :
    ComputableInPolyTime solveMAP encInput encNames ∧
    ∀ (I : Input) (h : Valid I), (network I h).IsInstance →
      (solveMAP I).Nodup ∧ (∀ k ∈ solveMAP I, k ∈ I.2.2.map Prod.fst) ∧
      (network I h).Feasible (selection I.2.2 (solveMAP I)) ∧
      ∀ x : Entry I.2.2 → ℝ, (network I h).LPFeasible x →
        2 * ((solveMAP I).length : ℝ) ≤ 3 * ∑ e, x e := by
  refine ⟨solveMAP_spec.1,?_⟩
  intro I h hi
  obtain ⟨hn,hk,hf,hb⟩ := solveMAP_spec.2 I h hi
  rw [selection_card h.2 hn hk] at hb
  exact ⟨hn,hk,hf,hb⟩

/-- Correctness on an arbitrary finite network under every faithful labelling.
The existence of a labelling is proved in `network_representable`. -/
theorem solveMAP_decode {V F E : Type} [Fintype V] [Fintype F] [Fintype E]
    [DecidableEq V] [DecidableEq E] {G : Network V F E} {I : Input} {h : Valid I}
    (v : V ≃ Vtx I) (f : F ≃ Entry I.2.1) (e : E ≃ Entry I.2.2)
    (hf : ∀ a, (network I h).free (f a) = (G.free a).map v)
    (he : ∀ a, (network I h).paid (e a) = (G.paid a).map v)
    (hG : G.IsInstance) :
    G.GoodOutput ((selection I.2.2 (solveMAP I)).map e.symm.toEmbedding) :=
  PolySolver.decode v f e hf he solveMAP_spec hG

end MAP.Backend
