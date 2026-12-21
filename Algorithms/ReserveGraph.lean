/- SPDX-License-Identifier: Apache-2.0 -/
module

public import CapacityGraph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range

/-!
# Reserved units of capacity

Give every compulsory edge copy a fresh key equal to its position in
the list of units. Parallel copies are counted separately even when
their original labels agree. The paid table and the vertex type stay
unchanged for the residual problem.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset Cslib.Multigraph Cslib.Complexity Turing.MultiTapeTM

def reserved (I : Input) (O H : List ℕ) : Input :=
  let es := (scaledGraph I O H).edges
  (I.1,(List.range es.length).zip es,I.2.2)

variable (I : Input) (h : Backend.Valid I) (O H : List ℕ)

private theorem scaled_loopless (a : ℕ × ℕ) (ha : a ∈ (scaledGraph I O H).edges)
    (hv : Backend.Valid I) : a.1 ≠ a.2 := by
  have good {t : Table} (ht : ValidTable I.1 t) (ha : a ∈ t.map Prod.snd) : a.1 ≠ a.2 := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact (ht.2 _ hr).2.2
  have paid {q : Backend.Row → Bool} (ha : a ∈ (I.2.2.filter q).map Prod.snd) : a.1 ≠ a.2 :=
    good hv.2 ((List.filter_sublist.map Prod.snd).subset ha)
  simp only [scaledGraph,List.mem_append] at ha
  rcases ha with (((ha | ha) | ha) | ha) | ha
  · exact good hv.1 ha
  · exact good hv.1 ha
  · exact paid ha
  · exact paid ha
  · exact paid ha

include h in
theorem reserved_valid : Backend.Valid (reserved I O H) := by
  refine ⟨⟨?_,?_⟩,h.2⟩
  · dsimp only [reserved]
    rw [List.map_fst_zip (by simp)]
    exact List.nodup_range
  · rintro ⟨i,a⟩ ha
    have hm := (List.of_mem_zip ha).2
    have hv := scaledGraph_valid I O H h a hm
    exact ⟨hv.1,hv.2,scaled_loopless I O H a hm h⟩

private theorem reserved_edges :
    (reserved I O H).2.1.map Prod.snd = (scaledGraph I O H).edges :=
  List.map_snd_zip (by simp)

private theorem rawCap_append {vs : List ℕ} (a b : List (ℕ × ℕ))
    (T : Finset {v // v ∈ vs}) :
    rawCap vs (a ++ b) T = rawCap vs a T + rawCap vs b T :=
  List.countP_append ..

/-- Each unit in either list contributes independently. In particular,
a key in both lists reserves three copies of its original edge. -/
theorem reserved_free (T : Finset (Vtx I)) :
    (edgeCut (network (reserved I O H) (reserved_valid I h O H)).free T).card =
      2 * (edgeCut (network I h).free T).card +
      2 * (edgeCut (network I h).paid T ∩ Backend.selection I.2.2 O).card +
      (edgeCut (network I h).paid T ∩ Backend.selection I.2.2 H).card := by
  refine (rawCap_rows (reserved_valid I h O H).1 T).symm.trans ?_
  change rawCap I.1 ((reserved I O H).2.1.map Prod.snd) T = _
  rw [reserved_edges]
  simp only [scaledGraph,rawCap_append,rawCap_rows h.1,rawCap_selected h.2,network]
  omega

@[fun_prop] theorem reserved_polytime :
    ComputableInPolyTime (fun x : Input × List ℕ × List ℕ => reserved x.1 x.2.1 x.2.2)
      (encProd encInput (encProd encNames encNames)) encInput := by
  have hi := ComputableInPolyTime.fst encInput (encProd encNames encNames)
  have ho := ComputableInPolyTime.snd encInput (encProd encNames encNames)
  have hg := scaledGraph_polytime.comp ((hi.prod ho.fst').prod ho.snd')
  have he := encGraph_edges_polyTime hg
  have hl := (ComputableInPolyTime.length (encProd encNat encNat)).comp he
  have hn := ComputableInPolyTime.range_binary.comp hl
  have hr := (ComputableInPolyTime.zip encNat (encProd encNat encNat)).comp (hn.prod he)
  exact hi.fst'.prod (hr.prod hi.snd'.snd')

end MAP.Backend.Face
