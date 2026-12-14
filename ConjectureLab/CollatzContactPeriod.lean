module

public import ConjectureLab.CollatzContactBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The slope comparison is periodic, including its tie rule
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

theorem Best.move (w : Best B y x t j) (m : v ≡ y [MOD 3^B])
    (r : 2^t*v+3^j*x = 2^t*y+3^j*u) : Best B v u t j := by
  constructor
  · intro z s i p a
    obtain ⟨b,q,_⟩ := Frontier.transplant p (m.of_dvd (Nat.pow_dvd_pow 3 a))
    exact w.maximal q a
  intro z s i p a e
  obtain ⟨rfl,rfl⟩ := Midpoints.gain_eq e
  obtain ⟨b,q,d⟩ := Frontier.transplant p (m.of_dvd (Nat.pow_dvd_pow 3 a))
  have l := Nat.mul_le_mul_left (3^i) (w.tie q a rfl)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^i by positivity)
  omega

theorem Best.move_iff (m : v ≡ y [MOD 3^B])
    (r : 2^t*v+3^j*x = 2^t*y+3^j*u) :
    Best B y x t j ↔ Best B v u t j :=
  ⟨fun w => w.move m r,fun w => w.move m.symm r.symm⟩

theorem shift_path (p : Path t j x y) (b : j ≤ B) (n : ℕ) :
    Path t j (index B t j*n+x) (3^B*n+y) := by
  unfold Partners.Path index
  rw [mul_assoc,orbit_shortcut_affine,oddSteps_affine,p.1,p.2,← mul_assoc,
    ← pow_add,Nat.add_sub_of_le b]
  exact ⟨rfl,rfl⟩

theorem pass_shift (n : ℕ) : Pass t h (2^t*3^h*n+x) ↔ Pass t h x := by
  let j := oddSteps t x
  let y := orbit shortcut t x
  have a := shift_path (show Path t j x y from ⟨rfl,rfl⟩) (Nat.le_add_right j h) n
  rw [index,Nat.add_sub_cancel_left] at a
  unfold Pass
  rw [a.1,a.2]
  symm
  apply Best.move_iff
  · change (3^(j+h)*n+y)%3^(j+h) = y%3^(j+h)
    rw [Nat.mul_add_mod]
  change 2^t*(3^(j+h)*n+y)+3^j*x = 2^t*y+3^j*(2^t*3^h*n+x)
  rw [pow_add]
  ring

theorem pass_mod : Pass t h x ↔ Pass t h (x%(2^t*3^h)) := by
  have a := pass_shift (t := t) (h := h) (x := x%(2^t*3^h)) (x/(2^t*3^h))
  rwa [Nat.div_add_mod] at a

theorem pass_congr (e : x ≡ z [MOD 2^t*3^h]) : Pass t h x ↔ Pass t h z :=
  pass_mod.trans ((congrArg (Pass t h) (show x%(2^t*3^h) = z%(2^t*3^h) from e)).to_iff.trans
    pass_mod.symm)

theorem pass_large (a : 2^t*3^h ≤ x) :
    Pass t h (x%(2^t*3^h)) ↔ Cheapest (oddSteps t x+h) (orbit shortcut t x) x :=
  pass_mod.symm.trans (pass_iff a)

end
end Contacts
end ConjectureLab.Collatz
