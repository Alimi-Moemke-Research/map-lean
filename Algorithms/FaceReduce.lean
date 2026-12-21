/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceSeparation
public import FaceTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import FaceWalkSpec
public import FaceDecode
public import MAP.CutBasis

/-!
# Reduction to a basic point of the cut system

The input gives a feasible vector by integer numerators in paid-table
order and a common positive denominator. The reduction needs no LP
optimizer. For the unboxed relaxation and unit costs it produces a sparse
point of no greater total mass.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset MAP.BasicPoint MAP.TightRows Turing.MultiTapeTM

def reduce (z : System) (c : Vec) (p : Point) : Point :=
  run (separate z) (limit z) c p

def sparsify (I : Input) (p : Point) : Point :=
  reduce ((I,2),false) (I.2.2.map fun _ => 1) p

variable (I : Input) (h : Backend.Valid I) (k : ℕ) (boxed : Bool) (p : Point)

noncomputable def prices (c : Vec) (e : Entry I.2.2) : ℝ :=
  (c.getD ((indexEquiv I.2.2 h.2).symm e).val 0 : ℤ)

theorem reduce_spec (c : Vec) (hc : c.length = I.2.2.length) (hnc : ∀ z ∈ c, 0 ≤ z)
    (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (hb : ∀ e, 0 ≤ decode I h p e ∧ (boxed = true → decode I h p e ≤ 1))
    (hf : Safe (network I h) (decode I h p) k) :
    let q := reduce ((I,k),boxed) c p
    let x := decode I h q
    q.1.length = I.2.2.length ∧ 0 < q.2 ∧
    (∀ e, 0 ≤ x e ∧ (boxed = true → x e ≤ 1)) ∧ Safe (network I h) x k ∧
    (∑ e, prices I h c e * x e) ≤ (∑ e, prices I h c e * decode I h p e) ∧
    ∀ r : Vtx I, HasBasis (network I h) x k r (if boxed then fractional x else support x) := by
  let q := reduce ((I,k),boxed) c p
  have hv := (valid_iff I h k boxed p).mpr ⟨hp,hd,hb,hf⟩
  have hn : ∀ v, Valid I.2.2.length (boxRows I.2.2.length boxed ∪ cutRows I k) v →
      ∀ i : Fin I.2.2.length, 0 ≤ v.1.getD i.val 0 :=
    fun v hv i => ((box_iff _ _ _).mp (fun _ hr => hv.2.2 _ (.inl hr)) i).1
  obtain ⟨hv',hker,hcost⟩ := run_spec (separate_spec I k boxed h)
    (rows_bound I k boxed) hn hc hnc hv
  obtain ⟨hq,hq',hb',hf'⟩ := (valid_iff I h k boxed q).mp hv'
  refine ⟨hq,hq',hb',hf',?_,decode_basis I h k boxed q hv' hker⟩
  change value c q ≤ value c p at hcost
  rw [value,value,decode_dot I h q c hc,decode_dot I h p c hc] at hcost
  exact hcost

theorem unit_prices (e : Entry I.2.2) : prices I h (I.2.2.map fun _ => 1) e = 1 := by
  let i := (indexEquiv I.2.2 h.2).symm e
  have hi := i.isLt
  change (((I.2.2.map fun _ => (1 : ℤ)).getD i.val 0 : ℤ) : ℝ) = 1
  simp [List.getD,hi]

/-- The support bound in Theorem B.1, computed from the supplied vector. -/
theorem sparsify_spec (hp : p.1.length = I.2.2.length) (hd : 0 < p.2)
    (h0 : ∀ e, 0 ≤ decode I h p e) (hf : (network I h).CutBounds (decode I h p)) :
    let q := sparsify I p
    let x := decode I h q
    q.1.length = I.2.2.length ∧ 0 < q.2 ∧
    (∀ e, 0 ≤ x e) ∧ (network I h).CutBounds x ∧
    (∑ e, x e) ≤ (∑ e, decode I h p e) ∧
    (support x).card ≤ 2 * Fintype.card (Vtx I) - 3 := by
  obtain ⟨hl,hd',hb,hf',hc,ht⟩ :=
    reduce_spec I h 2 false p (I.2.2.map fun _ => 1) (by simp)
      (by simp) hp hd (fun e => ⟨h0 e,by simp⟩) ((safe_two ..).mpr hf)
  simp only [unit_prices,one_mul] at hc
  refine ⟨hl,hd',fun e => (hb e).1,(safe_two ..).mp hf',hc,?_⟩
  by_cases hv : Nonempty (Vtx I)
  · obtain ⟨r⟩ := hv
    exact (ht r).bound
  · have he : IsEmpty (Entry I.2.2) :=
      ⟨fun e => hv ⟨⟨e.val.2.1,(h.2.2 _ e.property).1⟩⟩⟩
    exact (card_le_univ _).trans (by simp)

@[fun_prop] theorem reduce_time :
    ComputableInPolyTime (fun z : System × Vec × Point => reduce z.1 z.2.1 z.2.2)
      (encProd encSystem (encProd encVec encPoint)) encPoint := by
  have a := ComputableInPolyTime.fst encSystem (encProd encVec encPoint)
  have b := ComputableInPolyTime.snd encSystem (encProd encVec encPoint)
  have he := (run_polytime separate separate_polytime).comp
    ((a.prod (limit_polytime.comp a)).prod b)
  exact he

@[fun_prop] theorem sparsify_time :
    ComputableInPolyTime (fun z : Input × Point => sparsify z.1 z.2)
      (encProd encInput encPoint) encPoint := by
  have a := ComputableInPolyTime.fst encInput encPoint
  have b := ComputableInPolyTime.snd encInput encPoint
  have hc : ComputableInPolyTime (fun z : Input × Point => z.1.2.2.map fun _ => (1 : ℤ))
      (encProd encInput encPoint) encVec := by fun_prop
  have ht := ComputableInPolyTime.const (encIn := encProd encInput encPoint)
    (encOut := encNat) 2
  have hf := ComputableInPolyTime.const (encIn := encProd encInput encPoint)
    (encOut := encBool) false
  have he := reduce_time.comp (((a.prod ht).prod hf).prod (hc.prod b))
  exact he

end MAP.Backend.Face
