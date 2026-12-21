/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.EndpointCharge
import Mathlib.Tactic.Linarith

/-!
# Paid capacity leaving one confined component

Each original free label crossing the component projects to a matching
edge. The assignment to the charged separator determines its outer
endpoint uniquely, and the block tag of that endpoint recovers the
original label. Hence at most one unit of the cut demand can be free.
-/

@[expose] public section
namespace MAP.Endpoint

open Finset MAP.Separator MAP.Matching MAP.Flexibility
open Cslib.Combinatorics.HamiltonianAndGallai
open Cslib.Multigraph

variable {V F E : Type} (G : Network V F E) (A : Finset G.Block)
    [DecidableEq V] [DecidableEq F] [Fintype F] (hm : G.FreeMatching)
    (o : Orientation G) [Fintype V] [Fintype E]
    {x : E → ℝ} {D : Finset (Finset (Point G A))} {B K : Finset (Point G A)}

private theorem free_exit
    (hc : ChargeSet (graph G A hm o ∅) (matching G A) none D B)
    (hK : K ∈ confined D (neighborhood (graph G A hm o ∅)) B)
    {f : F} (hf : f ∈ edgeCut (Sym2.map (project G A hm o) ∘ G.free) K) :
    ∃ p ∈ B, ∃ q ∈ K, s(p,q) ∈ matching G A ∧ tag G A p = some (.inl f) := by
  obtain ⟨a,ha,b,hb,hab⟩ := mem_edgeCut.mp ((Contraction.mem_cut_lift _ _ K).mpr hf)
  have haK := (Contraction.mem_lift _).mp ha
  have hbK : project G A hm o b ∉ K := fun h =>
    (mem_compl.mp hb) ((Contraction.mem_lift _).mpr h)
  have haf : G.blockOf hm a = .inl f :=
    (G.blockOf_eq_pair hm).mpr (by rw [hab]; exact Sym2.mem_mk_left ..)
  have hbf : G.blockOf hm b = .inl f :=
    (G.blockOf_eq_pair hm).mpr (by rw [hab]; exact Sym2.mem_mk_right ..)
  have hn : (Sum.inl f : G.Block) ∉ A := by
    intro h
    have hr := (project_none G A hm o (v := a)).mpr (haf.symm ▸ h)
    exact hc.avoids K (mem_filter.mp hK).1 (hr ▸ haK)
  let z : Inactive G A := ⟨.inl f,hn⟩
  have hpa : project G A hm o a = some (z,o.side a) :=
    (project_some G A hm o).mpr ⟨haf,rfl⟩
  have hpb : project G A hm o b = some (z,o.side b) :=
    (project_some G A hm o).mpr ⟨hbf,rfl⟩
  have hp : s(project G A hm o b,project G A hm o a) ∈ matching G A := by
    rw [hpa,hpb]
    have hne := o.separates f a b hab
    cases ea : o.side a <;> cases eb : o.side b
    · exact False.elim (hne (ea.trans eb.symm))
    · rw [Sym2.eq_swap]
      exact pair_mem G A z
    · exact pair_mem G A z
    · exact False.elim (hne (ea.trans eb.symm))
  have hadj : (graph G A hm o ∅).Adj (project G A hm o b) (project G A hm o a) :=
    (graph G A hm o ∅).mem_edgeFinset.mp ((matching_ok G A hm o ∅).1 hp)
  exact ⟨_,confined_exits K hK _ haK _ hadj.symm hbK,_,haK,hp,by rw [hpb]; rfl⟩

/-- Each confined component has at least one unit of paid cut mass in
the original network. -/
theorem confined_paid (ha : A.Nonempty) (hx : G.CutBounds x)
    (hc : ChargeSet (graph G A hm o ∅) (matching G A) none D B)
    (hK : K ∈ confined D (neighborhood (graph G A hm o ∅)) B) :
    1 ≤ ∑ e ∈ edgeCut G.paid (Contraction.lift (project G A hm o) K), x e := by
  obtain ⟨f,hf⟩ := hc.assignment
  obtain ⟨p,hp⟩ := f.surjective ⟨K,hK⟩
  obtain ⟨q,hq,hpq⟩ := hf p
  rw [hp] at hq
  have hg : ¬ flexible G ∅ (tag G A q) := by
    rw [← matching_tag G A hpq]
    exact separator_inflexible G A hm o (hc.separator p.property)
  have hl := projected_bound G A hm o ha hx (hc.avoids K (mem_filter.mp hK).1) hq hg
  have htag (i : F) (hi : i ∈ edgeCut (Sym2.map (project G A hm o) ∘ G.free) K) :
      tag G A p.val = some (.inl i) := by
    obtain ⟨a,ha,b,hb,he,ht⟩ := free_exit G A hm o hc hK hi
    let a' : ↥B := ⟨a,ha⟩
    obtain ⟨v,hv,hav⟩ := hf a'
    have hvb : v = b := edgeMatching_eq_of_mk_mem (matching_ok G A hm o ∅) hav he
    have eq : f a' = ⟨K,hK⟩ := by
      apply Subtype.ext
      by_contra hn
      have hd := Gallai.pairwise_components _ _
        (hc.components (mem_filter.mp (f a').property).1) (hc.components (mem_filter.mp hK).1) hn
      exact disjoint_left.mp hd hv (hvb.symm ▸ hb)
    rw [f.injective (hp.trans eq.symm)]
    exact ht
  have hle : (edgeCut (Sym2.map (project G A hm o) ∘ G.free) K).card ≤ 1 :=
    card_le_one.mpr (fun i hi j hj =>
      Sum.inl.inj (Option.some.inj ((htag i hi).symm.trans (htag j hj))))
  have hreal : ((edgeCut (Sym2.map (project G A hm o) ∘ G.free) K).card : ℝ) ≤ 1 :=
    by exact_mod_cast hle
  have he : edgeCut G.paid (Contraction.lift (project G A hm o) K) =
      edgeCut (Sym2.map (project G A hm o) ∘ G.paid) K := by
    ext e
    exact Contraction.mem_cut_lift _ _ K
  rw [he]
  linarith only [hl,hreal]

end MAP.Endpoint
