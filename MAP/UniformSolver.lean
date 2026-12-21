/- SPDX-License-Identifier: Apache-2.0 -/
module

public import QuarterSolver
public import MAP.UniformHalf
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Polynomial-time rounding at a variable even cut demand

The input gives the original labelled graph, lists of the unit and
half-valued paid keys, and the demand in binary. The combined table
distinguishes free and paid keys. A single call to the even-capacity
rounding algorithm uses threshold twice the demand. Reading level two
from the paid part returns the purchased labels in input order.
-/

@[expose] public section
namespace MAP.Backend

open Finset MAP.EvenCuts WCut Cslib.Complexity Turing.MultiTapeTM

abbrev UniformInput := RoundingInput × ℕ
abbrev encUniformInput := encProd encRoundingInput encNat

def uniformWeights (d : RoundingInput) : Weights :=
  d.1.2.1.map (fun f => (freeTag f.1,2)) ++
    d.1.2.2.map (fun e => (paidTag e.1,
      if e.1 ∈ d.2.1 then 2 else if e.1 ∈ d.2.2 then 1 else 0))

def uniformJob (d : UniformInput) : Job :=
  (((d.1.1.1,combinedTable d.1.1),uniformWeights d.1),2 * d.2)

def roundUniform (d : UniformInput) : List ℕ :=
  levelKeys d.1.1 (roundWeights (uniformJob d)) 2

theorem uniformWeights_polytime :
    ComputableInPolyTime uniformWeights encRoundingInput encWeights := by
  unfold uniformWeights
  fun_prop

theorem uniformJob_polytime :
    ComputableInPolyTime uniformJob encUniformInput encJob := by
  have i := ComputableInPolyTime.fst encRoundingInput encNat
  have q := ComputableInPolyTime.snd encRoundingInput encNat
  have double : ComputableInPolyTime (fun k : ℕ => 2 * k) encNat encNat := by
    simp only [two_mul]
    fun_prop
  exact ((i.fst'.fst'.prod (combinedTable_polytime.comp i.fst')).prod
    (uniformWeights_polytime.comp i)).prod (double.comp q)

theorem roundUniform_polytime :
    ComputableInPolyTime roundUniform encUniformInput encNames := by
  have i := ComputableInPolyTime.fst encRoundingInput encNat
  have w := i.fst'.prod (even_rounding_polytime.1.comp uniformJob_polytime)
  exact levelKeys_polytime.comp (w.prod (ComputableInPolyTime.const 2))

theorem roundUniform_sublist (d : UniformInput) :
    (roundUniform d).Sublist (d.1.1.2.2.map Prod.fst) :=
  levelKeys_sublist _ _ _

private theorem lookup_uniform {W : Weights} {i c : ℕ}
    (hm : (i,c) ∈ W) (hu : ∀ d, (i,d) ∈ W → d = c) : lookupW W i = c := by
  induction W with
  | nil => simp at hm
  | cons p W ih =>
    obtain ⟨j,d⟩ := p
    by_cases h : j = i
    · subst j
      have hh := hu d List.mem_cons_self
      simp [lookupW,hh]
    have hn : (i,c) ≠ (j,d) := fun he => h (Prod.mk.inj he).1.symm
    have hh := ih ((List.mem_cons.mp hm).resolve_left hn)
      (fun a ha => hu a (List.mem_cons_of_mem _ ha))
    simpa only [lookupW,List.filter_cons,h,decide_false,Bool.false_eq_true,ite_false] using hh

theorem lookupW_uniformWeights (I : Input) (O H : List ℕ) (h : Valid I)
    (i : Entry I.2.1 ⊕ Entry I.2.2) :
    lookupW (uniformWeights (I,O,H)) (combinedEquiv I h i).val.1 = scaledWeight I O H i := by
  cases i with
  | inl f =>
    rw [combined_key_free,scaledWeight_free]
    apply lookup_uniform
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨f.val,f.property,rfl⟩)
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨g,_,hg⟩ := List.mem_map.mp hd
      exact (Prod.mk.inj hg).2.symm
    obtain ⟨e,_,he⟩ := List.mem_map.mp hd
    exact (paidTag_ne_freeTag _ _ (Prod.mk.inj he).1).elim
  | inr e =>
    rw [combined_key_paid,scaledWeight_paid]
    apply lookup_uniform
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨e.val,e.property,rfl⟩)
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨f,_,hf⟩ := List.mem_map.mp hd
      exact (freeTag_ne_paidTag _ _ (Prod.mk.inj hf).1).elim
    obtain ⟨r,_,hr⟩ := List.mem_map.mp hd
    obtain ⟨hk,hv⟩ := Prod.mk.inj hr
    rw [← hv,paidTag_injective hk]

/-- Every variable even demand is handled by the same polynomial-time
map. No matching hypothesis on mandatory edges is needed. -/
theorem uniform_even_spec (I : Input) (h : Valid I) (O H : List ℕ) (q : ℕ) (x : Entry I.2.2 → ℝ)
    (hq : 2 ∣ q) (hfeas : (network I h).UniformLP q x) (hx : Half.HalfIntegral x)
    (ho : selection I.2.2 O = Half.ones x) (hh : selection I.2.2 H = Half.halves x) :
      let ys := roundUniform ((I,O,H),q)
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).UniformFeasible q (selection I.2.2 ys) ∧
      ys.length ≤ (Half.ones x).card + 2 * (Half.halves x).card / 3 ∧
      3 * (ys.length : ℝ) ≤ 4 * (∑ e, x e) - (Half.ones x).card ∧
      (∀ e ∈ selection I.2.2 ys, 0 < x e) ∧
      Half.ones x ⊆ selection I.2.2 ys := by
  let a := combinedEquiv I h
  let w := fun e : Entry (combinedTable I) => lookupW (uniformWeights (I,O,H)) e.val.1
  let Z := roundWeights (uniformJob ((I,O,H),q))
  let z := fun e => lookupW Z (a e).val.1
  have he : ∀ i, w (a i) = Half.weight x i := by
    intro i
    exact (lookupW_uniformWeights I O H h i).trans (congrFun (scaledWeight_eq I O H x ho hh hx) i)
  have hg : ∀ i, endpoints (combined_valid I h) (a i) = Half.ends (network I h) i :=
    combined_endpoints I h
  have hs : Safe (endpoints (combined_valid I h)) w (2 * q) :=
    (safe_relabel a hg he).mp (Half.uniform_safe _ x hfeas hx)
  have hf : Finished (Half.ends (network I h)) (Half.weight x) z (2 * q) :=
    (even_rounding_polytime.2 I.1 (combinedTable I) (uniformWeights (I,O,H)) (2 * q)
      (combined_valid I h) (by omega) w (fun _ => rfl) hs).2.relabel a hg he
  obtain ⟨D,P,hd,hu,hc,hcut,hz⟩ := hf
  let ys := roundUniform ((I,O,H),q)
  have heq : selection I.2.2 ys = Half.purchase x D P := by
    ext e
    rw [Half.mem_purchase x hd hu]
    change e ∈ selection I.2.2 (levelKeys I Z 2) ↔ _
    rw [mem_levelKeys]
    change z (.inr e) = 2 ↔ _
    rw [hz,Half.change_paid x hd hu]
    split <;> simp_all
  have sub := roundUniform_sublist ((I,O,H),q)
  have hn : ys.Nodup := h.2.1.sublist sub
  have hk : ∀ i ∈ ys, i ∈ I.2.2.map Prod.fst := fun _ hi => sub.subset hi
  have hcard := selection_card h.2 hn hk
  have hb : ys.length ≤ (Half.ones x).card + 2 * (Half.halves x).card / 3 := by
    rw [← hcard,heq]
    exact Half.purchase_bound x hd hu hc
  refine ⟨hn,hk,?_,hb,?_,?_,?_⟩
  · intro S hS
    have h' := hcut S hS
    rw [hz,Half.cap_purchase _ x hd hu,← heq] at h'
    change q ≤ _ + (_ ∩ selection I.2.2 ys).card
    omega
  · have hc' := Half.real_bound x hx (Half.purchase_bound x hd hu hc)
    rw [← heq,hcard] at hc'
    exact hc'
  · intro e he'
    rw [heq,Half.mem_purchase x hd hu] at he'
    rcases he' with he'|he'
    · rw [(Half.mem_ones x).mp he']
      norm_num
    · have h' : Sum.inr e ∈ candidates (Half.weight (F := Entry I.2.1) x) :=
        hu ▸ mem_union_right D he'
      rw [(Half.paid_candidate x e).mp h']
      norm_num
  · intro e he'
    rw [heq,Half.mem_purchase x hd hu]
    exact .inl he'

theorem uniform_even_polytime :
    ComputableInPolyTime roundUniform encUniformInput encNames ∧
    ∀ (I : Input) (h : Valid I) (O H : List ℕ) (q : ℕ) (x : Entry I.2.2 → ℝ),
      2 ∣ q → (network I h).UniformLP q x → Half.HalfIntegral x →
      selection I.2.2 O = Half.ones x → selection I.2.2 H = Half.halves x →
      let ys := roundUniform ((I,O,H),q)
      ys.Nodup ∧ (∀ i ∈ ys, i ∈ I.2.2.map Prod.fst) ∧
      (network I h).UniformFeasible q (selection I.2.2 ys) ∧
      ys.length ≤ (Half.ones x).card + 2 * (Half.halves x).card / 3 ∧
      3 * (ys.length : ℝ) ≤ 4 * (∑ e, x e) - (Half.ones x).card ∧
      (∀ e ∈ selection I.2.2 ys, 0 < x e) := by
  refine ⟨roundUniform_polytime,?_⟩
  intro I h O H q x hq hfeas hx ho hh
  obtain ⟨hn,hk,hf,hb,hc,hs,_⟩ := uniform_even_spec I h O H q x hq hfeas hx ho hh
  exact ⟨hn,hk,hf,hb,hc,hs⟩

end MAP.Backend
