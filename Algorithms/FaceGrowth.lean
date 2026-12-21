/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceWalk
public import FaceContactTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import Mathlib.Data.Nat.Size
import Mathlib.Logic.Function.Iterate

/-!
# Bit growth during a walk to a basic point

Each accepted step adds a bounded number of bits to the common denominator
and to the sum of absolute numerators and denominator. These bounds hold
for every separation function, including on malformed inputs.
-/

@[expose] public section
namespace MAP.Backend.Face

open Turing.MultiTapeTM

/-- The sum of the magnitudes has no more bits than the encoded vector. -/
theorem norm_size_le (v : Vec) : (norm v).size ≤ (encVec v).length := by
  induction v with
  | nil => simp [norm]
  | cons z v ih =>
    rw [show norm (z :: v) = z.natAbs + norm v by simp [norm]]
    refine (Nat.size_add_le_max _ _).trans ?_
    simp only [encVec,encList_cons,List.length_append,length_delimit,length_encIntBin] at *
    omega

theorem member_le_norm {z : ℤ} {v : Vec} (hz : z ∈ v) : z.natAbs ≤ norm v := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hz
  have h := abs_get v i
  simp [List.getD, hi] at h
  exact Int.ofNat_le.mp (by rwa [Int.natCast_natAbs])

private theorem advance_sizes {n K : ℕ} {p : Point} {d : Vec} {r : Row}
    (hp : p.1.length = n) (hd : d.length = n) (hr : Small n r.1)
    (hk : r.2.natAbs ≤ K) (hdir : (norm d).size ≤ kernelBound n) :
    (norm (advance p d r).1 + (advance p d r).2).size ≤
        (norm p.1 + p.2).size + (K.size + 3 + kernelBound n) ∧
    (advance p d r).2.size ≤ p.2.size + kernelBound n := by
  constructor
  · have hc : (r.2.natAbs + 3).size ≤ K.size + 3 := by
      have := Nat.size_add_le_max r.2.natAbs 3
      have := Nat.size_le_size hk
      have : Nat.size 3 = 2 := by decide
      omega
    exact (Nat.size_le_size (advance_norm hp hd hr)).trans <|
      (Nat.size_mul_le _ _).trans <| Nat.add_le_add_left
        ((Nat.size_mul_le _ _).trans (Nat.add_le_add hc hdir)) _
  · change ((dot r.1 d).natAbs * p.2).size ≤ _
    rw [Nat.mul_comm]
    exact (Nat.size_mul_le _ _).trans <|
      Nat.add_le_add_left ((Nat.size_le_size (dot_natAbs_le hr hd)).trans hdir) _

private theorem step_growth (sep : Point → Row) (K : ℕ) (cost : Vec) {n i : ℕ} {s : State}
    (hn : s.1.1.length = n) (hrows : s.2.length ≤ i) (hi : i ≤ n)
    (hsmall : ∀ r ∈ s.2, Small n r) :
    let u := step sep K cost s
    u.1.1.length = n ∧ u.2.length ≤ i + 1 ∧ (∀ r ∈ u.2, Small n r) ∧
    (norm u.1.1 + u.1.2).size ≤ (norm s.1.1 + s.1.2).size + (K.size + 3 + kernelBound n) ∧
    u.1.2.size ≤ s.1.2.size + kernelBound n := by
  dsimp only [step]
  rw [hn]
  split
  · exact ⟨hn,Nat.le.step hrows,hsmall,Nat.le_add_right _ _,Nat.le_add_right _ _⟩
  split
  · next h =>
      obtain ⟨hd,hr,hk⟩ := (accepts_iff _ _ _ _).mp h
      have hdir : (norm (direction n cost s.2)).size ≤ kernelBound n := by
        rw [direction_norm]
        exact (norm_size_le _).trans (kernelVec_length_le (hrows.trans hi)
          (fun r hr => (hsmall r hr).1.le) (fun r hr => (hsmall r hr).2))
      refine ⟨by simp [advance,move,hn], Nat.succ_le_succ hrows, ?_,
        advance_sizes hn hd hr hk hdir⟩
      intro r hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hr
      · exact hsmall _ hm
  · exact ⟨hn,Nat.le.step hrows,hsmall,Nat.le_add_right _ _,Nat.le_add_right _ _⟩

/-- After at most one step per coordinate, the bit growth is at most linear in
the number of steps. A bound on the right-hand sides is needed only for the
numerators. -/
theorem walk_growth (sep : Point → Row) (K : ℕ) (cost : Vec) (p : Point) (i : ℕ)
    (hi : i ≤ p.1.length) :
    let n := p.1.length
    let s := (step sep K cost)^[i] (p,[])
    s.1.1.length = n ∧ s.2.length ≤ i ∧ (∀ r ∈ s.2, Small n r) ∧
    (norm s.1.1 + s.1.2).size ≤ (norm p.1 + p.2).size + i * (K.size + 3 + kernelBound n) ∧
    s.1.2.size ≤ p.2.size + i * kernelBound n := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨hn,hr,hsmall,hb,hd⟩ := ih (by omega)
    obtain ⟨hn',hr',hsmall',hb',hd'⟩ := step_growth sep K cost hn hr (by omega) hsmall
    dsimp only
    rw [Function.iterate_succ_apply']
    refine ⟨hn',hr',hsmall',?_,?_⟩
    · rw [Nat.succ_mul,← Nat.add_assoc]
      exact hb'.trans (Nat.add_le_add_right hb _)
    · rw [Nat.succ_mul,← Nat.add_assoc]
      exact hd'.trans (Nat.add_le_add_right hd _)

theorem walk_denominator (sep : Point → Row) (K : ℕ) (cost : Vec) (p : Point) (i : ℕ)
    (hi : i ≤ p.1.length) :
    (encNat ((step sep K cost)^[i] (p,[])).1.2).length ≤
      (encNat p.2).length + i * kernelBound p.1.length := by
  simp only [length_encNat_eq_size]
  exact (walk_growth sep K cost p i hi).2.2.2.2

theorem run_denominator (sep : Point → Row) (K : ℕ) (cost : Vec) (p : Point) :
    (encNat (run sep K cost p).2).length ≤
      (encNat p.2).length + p.1.length * kernelBound p.1.length :=
  walk_denominator sep K cost p _ le_rfl

/-- An upper bound including the framing bits for point coordinates. -/
theorem point_length_le {p : Point} {m bits : ℕ} (hn : p.1.length ≤ m)
    (hb : (norm p.1 + p.2).size ≤ bits) :
    (encPoint p).length ≤ 2 * (m * (2 * (bits + 1) + 1)) + 1 + bits := by
  have hv : (encVec p.1).length ≤ m * (2 * (bits + 1) + 1) := by
    refine (length_encList_le encIntBin p.1 (b := bits + 1) ?_).trans (Nat.mul_le_mul_right _ hn)
    intro z hz
    rw [length_encIntBin]
    exact Nat.succ_le_succ ((Nat.size_le_size
      ((member_le_norm hz).trans (Nat.le_add_right _ _))).trans hb)
  have hd := (Nat.size_le_size (Nat.le_add_left p.2 (norm p.1))).trans hb
  simp only [encPoint,length_encProd,length_encNat_eq_size]
  omega

private theorem state_length_le {s : State} {n m bits : ℕ} (hn : s.1.1.length = n)
    (hnm : n ≤ m) (hr : s.2.length ≤ m) (hsmall : ∀ r ∈ s.2, Small n r)
    (hb : (norm s.1.1 + s.1.2).size ≤ bits) :
    (encState s).length ≤ 2 * (2 * (m * (2 * (bits + 1) + 1)) + 1 + bits) + 1 +
      m * (2 * (m * 5) + 1) := by
  have hv := point_length_le (hn.le.trans hnm) hb
  have hrows := kernel_input_length_le hr (fun r hr => (hsmall r hr).1.le.trans hnm)
    (fun r hr => (hsmall r hr).2)
  simp only [length_encProd,encUnary_apply,List.length_replicate] at hrows
  simp only [encState,length_encProd,encVec] at *
  omega

private def stateSize (c d m : ℕ) : ℕ :=
  let bits := m + 1 + m * (m + 3 + c * (m + 1) ^ d)
  2 * (2 * (m * (2 * (bits + 1) + 1)) + 1 + bits) + 1 + m * (2 * (m * 5) + 1)

/-- The encoded state has polynomial length uniformly in the oracle and
the cost vector, including for unsuccessful steps. -/
theorem walk_bounded :
    ∃ f : ℕ → ℕ, Cslib.PolynomiallyBounded f ∧
      ∀ (sep : Point → Row) (K : ℕ) (cost : Vec) (p : Point) (i : ℕ), i ≤ p.1.length →
        (encState ((step sep K cost)^[i] (p,[]))).length ≤
          f ((encNat K).length + (encPoint p).length) := by
  obtain ⟨c,d,hc⟩ := (PolyBounded.of_polynomiallyBounded id kernelBound_poly).exists_le
  refine ⟨stateSize c d,by unfold stateSize; dsimp only; fun_prop,?_⟩
  intro sep K cost p i hi
  let m := (encNat K).length + (encPoint p).length
  have hkm : K.size ≤ m := by rw [← length_encNat_eq_size]; exact Nat.le_add_right _ _
  have hp : (encPoint p).length ≤ m := Nat.le_add_left _ _
  have hv := (length_le_encProd_left encVec encNat p).trans hp
  have hd := (length_le_encProd_right encVec encNat p).trans hp
  rw [length_encNat_eq_size] at hd
  have hnm := (length_le_length_encList encIntBin p.1).trans hv
  have hinit := (Nat.size_add_le_max (norm p.1) p.2).trans
    (Nat.succ_le_succ (max_le ((norm_size_le p.1).trans hv) hd))
  have hk : kernelBound p.1.length ≤ c * (m + 1) ^ d :=
    (hc p.1.length).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.add_le_add_right hnm 1) d))
  obtain ⟨hn,hr,hsmall,hb,_⟩ := walk_growth sep K cost p i hi
  have him := hi.trans hnm
  exact state_length_le hn hnm (hr.trans him) hsmall
    (hb.trans (Nat.add_le_add hinit (Nat.mul_le_mul him (Nat.add_le_add
      (Nat.add_le_add_right hkm 3) hk))))

end MAP.Backend.Face
