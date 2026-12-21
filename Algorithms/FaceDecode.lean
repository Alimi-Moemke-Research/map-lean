/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceCutRows
public import MAP.FaceBasis
public import FaceBox
public import Mathlib.Data.List.NodupEquivFin
import MAP.EvenCuts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Decoding integer cut rows

The paid-table order identifies integer coordinates with the original
paid labels. Every encoded cut slack, divided by the common denominator,
is exactly the excess above demand of the corresponding network cut.
This identification also transports the kernel condition on tight rows.
-/

@[expose] public section
namespace MAP.Backend.Face

open Finset MAP.TightRows MAP.BasicPoint Cslib.Multigraph Cslib.WeightedCut

def indexEquiv (t : Table) {vs : List ℕ} (h : ValidTable vs t) :
    Fin t.length ≃ Entry t :=
  List.Nodup.getEquiv t (h.1.of_map Prod.fst)

theorem indexEquiv_get (t : Table) {vs : List ℕ} (h : ValidTable vs t) (i : Fin t.length) :
    (indexEquiv t h i).val = t.get i := rfl

variable (I : Input) (h : Backend.Valid I)

noncomputable def decode (p : Point) (e : Entry I.2.2) : ℝ :=
  (p.1.getD ((indexEquiv I.2.2 h.2).symm e).val 0 : ℤ) / (p.2 : ℝ)

@[simp] theorem decode_get (p : Point) (i : Fin I.2.2.length) :
    decode I h p (indexEquiv I.2.2 h.2 i) = (p.1.getD i.val 0 : ℤ) / (p.2 : ℝ) := by
  rw [decode,Equiv.symm_apply_apply]

/-- Integer costs in table order evaluate to the same objective after decoding. -/
theorem decode_dot (p : Point) (c : Vec) (hc : c.length = I.2.2.length) :
    (dot c p.1 : ℝ) / p.2 = ∑ e, (c.getD ((indexEquiv I.2.2 h.2).symm e).val 0 : ℝ) *
      decode I h p e := by
  rw [dot_eq hc,Int.cast_sum,div_eq_mul_inv,sum_mul]
  refine sum_equiv (indexEquiv I.2.2 h.2) (fun _ => by simp) (fun i _ => ?_)
  rw [Int.cast_mul,Equiv.symm_apply_apply,decode_get,div_eq_mul_inv,mul_assoc]

theorem flag_eq {t : Table} {vs S : List ℕ} (ht : ValidTable vs t)
    {T : Finset {v // v ∈ vs}} (hv : ∀ v : {v // v ∈ vs}, v.val ∈ S ↔ v ∈ T)
    (e : Entry t) :
    cutFlag S e.val = if e ∈ edgeCut (endpoints ht) T then 1 else 0 := by
  let a : {v // v ∈ vs} := ⟨e.val.2.1,(ht.2 _ e.property).1⟩
  let b : {v // v ∈ vs} := ⟨e.val.2.2,(ht.2 _ e.property).2.1⟩
  have he : endpoints ht e = s(a,b) := rfl
  have hw : (¬ (a.val ∈ S ↔ b.val ∈ S)) ↔ e ∈ edgeCut (endpoints ht) T := by
    rw [hv,hv,EvenCuts.mem_cut_of_eq he]
    tauto
  exact if_congr hw rfl rfl

private theorem flag_sum {t : Table} {vs S : List ℕ} (ht : ValidTable vs t)
    {T : Finset {v // v ∈ vs}} (hv : ∀ v : {v // v ∈ vs}, v.val ∈ S ↔ v ∈ T) :
    (t.map (cutFlag S)).sum = ((edgeCut (endpoints ht) T).card : ℤ) := by
  have he : t.toFinset = (univ : Finset (Entry t)).image Subtype.val := by
    ext e
    rw [List.mem_toFinset,mem_image]
    exact ⟨fun h => ⟨⟨e,h⟩,mem_univ _,rfl⟩,fun ⟨f,_,he⟩ => he ▸ f.property⟩
  rw [← List.sum_toFinset _ (ht.1.of_map Prod.fst),he,sum_image Subtype.val_injective.injOn]
  simp_rw [flag_eq ht hv]
  rw [sum_boole,filter_mem_eq_inter,univ_inter]

variable (k : ℕ) {S : List ℕ} {T : Finset (Vtx I)}

theorem cut_direction (hv : ∀ v : Vtx I, v.val ∈ S ↔ v ∈ T) (d : Entry I.2.2 → ℝ) :
    (∑ i : Fin I.2.2.length,
      ((cutRow I k S).1.getD i.val 0 : ℝ) * d (indexEquiv I.2.2 h.2 i)) =
    ∑ e ∈ edgeCut (network I h).paid T, d e := by
  rw [← row_sum (network I h) d T]
  refine sum_equiv (indexEquiv I.2.2 h.2) (fun _ => by simp) (fun i _ => ?_)
  have he : (cutRow I k S).1.getD i.val 0 =
      cutFlag S (indexEquiv I.2.2 h.2 i).val := by
    simp [cutRow,List.getD,i.isLt,indexEquiv_get]
  rw [he,flag_eq h.2 hv,row]
  simp only [Int.cast_ite,Int.cast_one,Int.cast_zero,network]
  rfl

theorem cut_slack (p : Point) (hp : 0 < p.2)
    (hv : ∀ v : Vtx I, v.val ∈ S ↔ v ∈ T) :
    (slack (cutRow I k S) p : ℝ) / p.2 = capacity (network I h) (decode I h p) T - k := by
  have hd : (p.2 : ℝ) ≠ 0 := by positivity
  have hlen : (cutRow I k S).1.length = I.2.2.length := List.length_map _
  have hfree : (cutRow I k S).2 =
      (k : ℤ) - (edgeCut (network I h).free T).card := by
    rw [cutRow]
    exact congrArg ((k : ℤ) - ·) (flag_sum h.1 hv)
  rw [slack,dot_eq hlen,hfree,capacity,← cut_direction I h k hv]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,Int.cast_sum,sub_div,
    mul_div_cancel_right₀ _ hd,decode_get]
  simp only [div_eq_mul_inv,sum_mul,mul_assoc]
  ring

theorem decode_shore (S : List ℕ) (hn : S.toFinset.Nonempty)
    (hs : S.toFinset ⊂ I.1.toFinset) :
    ∃ T : Finset (Vtx I), IsNonTrivialCut T ∧ ∀ v : Vtx I, v.val ∈ S ↔ v ∈ T := by
  let T := (univ : Finset (Vtx I)).filter fun v => v.val ∈ S
  have hv (v : Vtx I) : v.val ∈ S ↔ v ∈ T := by simp [T]
  obtain ⟨i,hi⟩ := hn
  refine ⟨T,⟨⟨⟨i,List.mem_toFinset.mp (hs.1 hi)⟩,(hv _).mp (List.mem_toFinset.mp hi)⟩,
    fun ht => hs.2 ?_⟩,hv⟩
  intro j hj
  exact List.mem_toFinset.mpr ((hv ⟨j,List.mem_toFinset.mp hj⟩).mpr (ht.symm ▸ mem_univ _))

private theorem encode_shore (T : Finset (Vtx I)) (ht : IsNonTrivialCut T) :
    ∃ S : List ℕ, cutRow I k S ∈ cutRows I k ∧ ∀ v : Vtx I, v.val ∈ S ↔ v ∈ T := by
  let U := T.image Subtype.val
  have hv (v : Vtx I) : v.val ∈ U ↔ v ∈ T := by
    rw [show U = T.image Subtype.val from rfl,mem_image]
    exact ⟨fun ⟨u,hu,he⟩ => (Subtype.ext he : u = v) ▸ hu,fun h => ⟨v,h,rfl⟩⟩
  have hs : U ⊂ I.1.toFinset := by
    constructor
    · intro i hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hi
      exact List.mem_toFinset.mpr v.property
    · intro h
      exact ht.2 (eq_univ_of_forall fun v => (hv v).mp (h (List.mem_toFinset.mpr v.property)))
  refine ⟨U.toList,⟨U.toList,?_,?_,rfl⟩,fun v => by rw [mem_toList,hv]⟩
  · rw [toList_toFinset]
    exact ht.1.image _
  · rwa [toList_toFinset]

theorem decode_cut_iff (p : Point) (hp : 0 < p.2) :
    (∀ r ∈ cutRows I k, 0 ≤ slack r p) ↔ Safe (network I h) (decode I h p) k := by
  have hd : (0 : ℝ) < p.2 := by positivity
  have he {S : List ℕ} {T : Finset (Vtx I)} (hv : ∀ v : Vtx I, v.val ∈ S ↔ v ∈ T) :
      0 ≤ slack (cutRow I k S) p ↔ (k : ℝ) ≤ capacity (network I h) (decode I h p) T := by
    conv_rhs => rw [← sub_nonneg]
    rw [← cut_slack I h k p hp hv,le_div_iff₀ hd,zero_mul]
    exact_mod_cast Iff.rfl
  constructor
  · intro hn T ht
    obtain ⟨S,hS,hv⟩ := encode_shore I k T ht
    exact (he hv).mp (hn _ hS)
  · rintro hs _ ⟨S,hn,hS,rfl⟩
    obtain ⟨T,ht,hv⟩ := decode_shore I S hn hS
    exact (he hv).mpr (hs T ht)

variable (boxed : Bool) (p : Point)

theorem decode_box_iff (hp : 0 < p.2) :
    (∀ r ∈ boxRows I.2.2.length boxed, 0 ≤ slack r p) ↔
      ∀ e, 0 ≤ decode I h p e ∧ (boxed = true → decode I h p e ≤ 1) := by
  have hd : (0 : ℝ) < p.2 := by positivity
  rw [box_iff,← (indexEquiv I.2.2 h.2).forall_congr_right]
  refine forall_congr' (fun i => ?_)
  rw [decode_get,le_div_iff₀ hd,zero_mul,div_le_iff₀ hd,one_mul]
  exact_mod_cast Iff.rfl

theorem valid_iff :
    Valid I.2.2.length (boxRows I.2.2.length boxed ∪ cutRows I k) p ↔
      p.1.length = I.2.2.length ∧ 0 < p.2 ∧
      (∀ e, 0 ≤ decode I h p e ∧ (boxed = true → decode I h p e ≤ 1)) ∧
      Safe (network I h) (decode I h p) k := by
  unfold Valid
  refine and_congr_right (fun _ => and_congr_right (fun hp => ?_))
  rw [← decode_box_iff I h boxed p hp,← decode_cut_iff I h k p hp,Set.forall_mem_union]

private theorem coordinate_zero {n : ℕ} (d : Fin n → ℝ)
    (hz : ∀ i : Fin n, p.1.getD i.val 0 = 0 ∨
      (boxed = true ∧ p.1.getD i.val 0 = (p.2 : ℤ)) → d i = 0)
    (r : Row) (hr : r ∈ boxRows n boxed) (ht : slack r p = 0) :
    (∑ i : Fin n, (r.1.getD i.val 0 : ℝ) * d i) = 0 := by
  obtain ⟨i,rfl|⟨hb,rfl⟩⟩ := hr
  · have hi : p.1.getD i.val 0 = 0 := by simpa [slack,dot_unit p.1 i.isLt] using ht
    apply sum_eq_zero
    intro j _
    by_cases h : j.val = i.val
    · rw [Fin.ext h,hz i (.inl hi),mul_zero]
    · simp only [unit_get j.isLt,ite_eq_right h,Int.cast_zero,zero_mul]
  · simp only [slack,dot_negUnit p.1 i.isLt] at ht
    have hi : p.1.getD i.val 0 = (p.2 : ℤ) := by omega
    apply sum_eq_zero
    intro j _
    by_cases h : j.val = i.val
    · rw [Fin.ext h,hz i (.inr ⟨hb,hi⟩),mul_zero]
    · simp only [negUnit_get j.isLt,ite_eq_right h,Int.cast_zero,zero_mul]

/-- If the encoded tight rows have trivial common kernel, the decoded
point has a laminar basis on the columns away from their bounds. -/
theorem decode_basis
    (hv : Valid I.2.2.length (boxRows I.2.2.length boxed ∪ cutRows I k) p)
    (hker : ∀ y : Fin I.2.2.length → ℝ,
      (∀ r ∈ boxRows I.2.2.length boxed ∪ cutRows I k, slack r p = 0 →
        ∑ i : Fin I.2.2.length, (r.1.getD i.val 0 : ℝ) * y i = 0) → y = 0)
    (r : Vtx I) :
    HasBasis (network I h) (decode I h p) k r
      (if boxed then fractional (decode I h p) else support (decode I h p)) := by
  obtain ⟨_,hp,hbox,hs⟩ := (valid_iff I h k boxed p).mp hv
  have hd : (0 : ℝ) < p.2 := by positivity
  apply MAP.Face.basis_of_annihilator (fun e => (hbox e).1) hs
  · intro e he
    split at he
    · exact (mem_fractional.mp he).1
    · exact mem_support.mp he
  intro d hz ht
  have hy : (fun i => d (indexEquiv I.2.2 h.2 i)) = 0 := by
    refine hker _ (fun a ha hsl => ?_)
    rcases ha with ha | ha
    · refine coordinate_zero boxed p _ ?_ _ ha hsl
      intro i hi
      apply hz
      rcases hi with h0 | ⟨hb,h1⟩
      · split
        · rw [mem_fractional,decode_get,h0,Int.cast_zero,zero_div]
          simp
        · rw [mem_support,decode_get,h0,Int.cast_zero,zero_div]
          simp
      · rw [ite_eq_left hb,mem_fractional,decode_get,h1,Int.cast_natCast,div_self hd.ne']
        simp
    · obtain ⟨S,hn,hS,rfl⟩ := ha
      obtain ⟨T,hT,hco⟩ := decode_shore I S hn hS
      rw [cut_direction I h k hco]
      apply ht T
      refine ⟨hT,sub_eq_zero.mp ?_⟩
      rw [← cut_slack I h k p hp hco,hsl,Int.cast_zero,zero_div]
  funext e
  obtain ⟨i,rfl⟩ := (indexEquiv I.2.2 h.2).surjective e
  exact congrFun hy i

end MAP.Backend.Face
