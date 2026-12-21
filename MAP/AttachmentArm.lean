/- SPDX-License-Identifier: Apache-2.0 -/
module

public import MAP.AttachmentCuts

/-!
# Lifting a cut through the two arm triangles

A normal spanning path has center at port zero. At a middle attachment we
keep only the edge opposite the incoming link. The other triangle's center
is the junction left after reducing this site. This local calculation
checks the four middle choices as well as an unchanged double section.
-/

@[expose] public section
namespace MAP.Attachment.Expanded

abbrev Panel := Fin 3 → Bool

/-- The selected two edges form a star at 0. If p is nonzero, replace
that star by its one branch avoiding port p and the incoming link. -/
def armBuy (p : Fin 3) (g : Bool) (x : Panel) : ℕ :=
  (if p=1 then bit g (x 1) else bit (x 0) (x 1)) +
  (if p=2 then bit g (x 2) else bit (x 0) (x 2))

def fullArm (r t : Fin 3) (o u g : Bool) (A B : Panel) : ℕ :=
  bit u (A 0) + bit (B 0) o + bit (A 1) (B 1) + bit (A 2) (B 2) +
  armBuy r g A + armBuy t g B

def junction (r t : Fin 3) (u : Bool) (A B : Panel) : Bool :=
  if r ≠ 0 then B 0 else if t ≠ 0 then A 0 else u

def monochrome (b : Bool) (p : Panel) : Prop := ∀ i, p i = b
instance (b : Bool) (p : Panel) : Decidable (monochrome b p) := by
  unfold monochrome
  infer_instance

def validArm (r t : Fin 3) (o u g : Bool) (A B : Panel) : Prop :=
  let w := junction r t u A B
  let c := fullArm r t o u g A B
  bit o w + bit w u + (if r ≠ 0 ∨ t ≠ 0 then bit g w else 0) ≤ c ∧
  (o = u → (r ≠ 0 ∨ t ≠ 0 → g = u) → c < 2 →
    monochrome u A ∧ monochrome u B)

instance (r t : Fin 3) (o u g : Bool) (A B : Panel) :
    Decidable (validArm r t o u g A B) := by unfold validArm; infer_instance

def panel (a b c : Bool) : Panel := fun i => if i=0 then a else if i=1 then b else c

def checkArm (r t : Fin 3) : Prop :=
  ∀ o u g a b c d e f : Bool, validArm r t o u g (panel a b c) (panel d e f)

instance (r t : Fin 3) : Decidable (checkArm r t) := by unfold checkArm; infer_instance

set_option maxHeartbeats 2400000 in
theorem check0 : checkArm 0 0 := by decide
set_option maxHeartbeats 2400000 in
theorem checkA1 : checkArm 1 0 := by decide
set_option maxHeartbeats 2400000 in
theorem checkA2 : checkArm 2 0 := by decide
set_option maxHeartbeats 2400000 in
theorem checkB1 : checkArm 0 1 := by decide
set_option maxHeartbeats 2400000 in
theorem checkB2 : checkArm 0 2 := by decide

theorem arm_valid {r t : Fin 3} (h : r = 0 ∨ t = 0) (o u g : Bool) (A B : Panel) :
    validArm r t o u g A B := by
  have hc : checkArm r t := by
    rcases h with rfl | rfl
    · rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with rfl|rfl|rfl
      · exact check0
      · exact checkB1
      · exact checkB2
    · rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with rfl|rfl|rfl
      · exact check0
      · exact checkA1
      · exact checkA2
  have hp (x : Panel) : panel (x 0) (x 1) (x 2) = x := by
    funext i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl <;> rfl
  simpa only [hp] using hc o u g (A 0) (A 1) (A 2) (B 0) (B 1) (B 2)

end MAP.Attachment.Expanded
