/- SPDX-License-Identifier: Apache-2.0 -/
module

public import FaceBox
public import FaceCuts
import FaceOps
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Separation for the full system of coordinate and cut inequalities

Check the coordinate constraints first. When all of them hold, the
scaled weights in the cut separator are nonnegative. Every returned
violation is an inequality of the original system.
-/

@[expose] public section
namespace MAP.Backend.Face

open Turing.MultiTapeTM

abbrev System := (Input × ℕ) × Bool
abbrev encSystem := encProd (encProd encInput encNat) encBool

def separate (z : System) (p : Point) : Row :=
  let r := boxSep z.2 p
  if slack r p < 0 then r else cutSep z.1.1 z.1.2 p

/-- Uniform bound on the absolute values of all right sides. -/
def limit (z : System) : ℕ := z.1.2 + z.1.1.2.1.length + 1

@[fun_prop] theorem separate_polytime :
    ComputableInPolyTime (fun x : System × Point => separate x.1 x.2)
      (encProd encSystem encPoint) encRow := by
  have hs := ComputableInPolyTime.fst encSystem encPoint
  have hp := ComputableInPolyTime.snd encSystem encPoint
  have hb := boxSep_polytime.comp (hs.snd'.prod hp)
  have hc := cutSep_polytime.comp (hs.fst'.prod hp)
  have ht := ComputableInPolyTime.intBin_lt' (slack_polytime.comp (hb.prod hp)) (.const 0)
  have h := ComputableInPolyTime.ite ht hb hc
  simpa only [separate,decide_eq_true_eq,Function.comp_apply] using! h

@[fun_prop] theorem limit_polytime : ComputableInPolyTime limit encSystem encNat := by
  have he (t : Table) : t.length = (t.map fun _ => (1 : ℕ)).sum := by
    induction t with
    | nil => rfl
    | cons e t ih => rw [List.length_cons,List.map_cons,List.sum_cons,ih,Nat.add_comm]
  unfold limit
  simp_rw [he]
  fun_prop

theorem separate_spec (I : Input) (k : ℕ) (boxed : Bool) (h : Backend.Valid I) :
    Separates I.2.2.length (boxRows I.2.2.length boxed ∪ cutRows I k)
      (separate ((I,k),boxed)) := by
  intro p hlen hp
  obtain ⟨hb,hrow⟩ := boxSep_spec I.2.2.length boxed p hlen hp
  dsimp only [separate]
  split
  next hneg =>
    have hr := hrow hneg
    exact ⟨iff_of_false (not_le_of_gt hneg) (fun hs => not_le_of_gt hneg (hs _ (.inl hr))),
      fun _ => .inl hr⟩
  next hnonneg =>
    have hb' := hb.mp (le_of_not_gt hnonneg)
    have hn := (box_iff _ _ _).mp hb'
    obtain ⟨hc,hm⟩ := cutSep_spec I k h p hlen hp (fun i => (hn i).1)
    refine ⟨⟨?_,fun hs => hc.mpr fun r hr => hs r (.inr hr)⟩,fun hv => .inr (hm hv)⟩
    intro hv r hr
    exact hr.elim (hb' r) (hc.mp hv r)

private theorem flag_bound (S : List ℕ) (t : Table) :
    0 ≤ (t.map (cutFlag S)).sum ∧ (t.map (cutFlag S)).sum ≤ (t.length : ℤ) := by
  induction t with
  | nil => simp
  | cons e t ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,cutFlag]
    split <;> omega

theorem rows_bound (I : Input) (k : ℕ) (boxed : Bool) :
    ∀ r ∈ boxRows I.2.2.length boxed ∪ cutRows I k,
      Small I.2.2.length r.1 ∧ r.2.natAbs ≤ limit ((I,k),boxed) := by
  rintro r (hb | hc)
  · refine ⟨boxSmall hb,?_⟩
    obtain ⟨i,rfl | ⟨_,rfl⟩⟩ := hb <;> simp [limit]
  · refine ⟨cutSmall I k hc,?_⟩
    obtain ⟨S,_,_,rfl⟩ := hc
    have := flag_bound S I.2.1
    dsimp only [cutRow,limit]
    omega

end MAP.Backend.Face
