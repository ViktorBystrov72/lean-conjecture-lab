module

public import ConjectureLab.Pack18.FastLocal

/-!
# Kernel reduction of the homogeneous vertex inequalities

These are the same tests as in Plane and Batch. Writing saturated natural
number primitives here avoids type class projections in the innermost loop.
-/
@[expose] public section
namespace ConjectureLab.Pack18.Clip.Fast

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul

def point (l r : Plane) (v : Batch) : Bool :=
  let x := l.a
  let y := l.b
  let z := l.k
  let u := r.a
  let w := r.b
  let t := r.k
  let d := x *ₙ w +ₙ 134217728 *ₙ y +ₙ 134217728 *ₙ u -ₙ
    (u *ₙ y +ₙ 134217728 *ₙ w +ₙ 134217728 *ₙ x)
  let a₁ := z *ₙ w +ₙ 1152921504606846976 *ₙ y +ₙ 134217728 *ₙ t
  let a₂ := t *ₙ y +ₙ 1152921504606846976 *ₙ w +ₙ 134217728 *ₙ z
  let b₁ := x *ₙ t +ₙ 134217728 *ₙ z +ₙ 1152921504606846976 *ₙ u
  let b₂ := u *ₙ z +ₙ 134217728 *ₙ t +ₙ 1152921504606846976 *ₙ x
  let a := a₁ -ₙ a₂
  let b := b₁ -ₙ b₂
  let hi := v.k *ₙ d +ₙ v.ones *ₙ (134217728 *ₙ (a +ₙ b))
  let lo := v.a *ₙ a +ₙ v.b *ₙ b +ₙ v.ones *ₙ (1152921504606846976 *ₙ d +ₙ 1)
  Nat.ble a₂ a₁ && Nat.ble b₂ b₁ &&
    (Nat.blt 0 d && Nat.blt d 72057594037927936 &&
      Nat.blt a 1237940039285380274899124224 && Nat.blt b 1237940039285380274899124224) &&
    Nat.beq (Nat.land (v.top +ₙ hi -ₙ lo) v.top) v.top

theorem point_eq (l r : Plane) (v : Batch) : point l r v = crossing l r v.test := by
  rfl

def visit (v : Batch) (first : Plane) : Plane → Poly → Bool
  | prev, [] => point prev first v
  | prev, i::rest => point prev i v && visit v first i rest

def cycle (v : Batch) : Poly → Bool
  | [] => false
  | i::rest => visit v i i rest

theorem visit_eq (v : Batch) (first prev : Plane) (ps : Poly) :
    visit v first prev ps = Clip.visit v.test first prev ps := by
  induction ps generalizing prev with
  | nil => exact point_eq _ _ _
  | cons l ls ih => rw [visit,Clip.visit,point_eq,ih]

theorem cycle_eq (v : Batch) (ps : Poly) :
    cycle v ps = Clip.cycle v.test ps := by
  cases ps
  · rfl
  · exact visit_eq _ _ _ _

def remove (ps : Poly) (c : Nat) (v : Batch) : Option Poly :=
  if (Code.count c).beq 0 then
    if cycle v ps then some [] else none
  else
    if (Code.line c).valid && cycle v (Code.cap ps c) then
      some (Code.after ps c (Code.line c))
    else none

theorem remove_eq (ps : Poly) (c : Nat) (v : Batch) :
    remove ps c v = Clip.remove ps c v.test := by
  simp only [remove,Clip.remove,Nat.beq_eq,cycle_eq]

end ConjectureLab.Pack18.Clip.Fast
