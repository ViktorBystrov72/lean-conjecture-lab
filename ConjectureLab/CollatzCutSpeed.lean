module

public import ConjectureLab.CollatzCutLoops
public import ConjectureLab.CollatzCutExclusion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An explicit lower bound for the net number of rises

For paths above a fixed floor M, bound the error at a rise by a
factor (3M+1)/(3M). This only uses the lower bound at the inputs.
The strict numerical comparison at M = 512 is an integer inequality.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {A : ℕ → Prop} {m t d b x y a c : ℕ}

theorem upper_step (edge : Allowed x y) (hi : m ≤ x) :
    (2*(3*m))*y ≤ 3^rise x y * (3*m+1)*x := by
  rcases edge with rfl | ⟨odd,rfl⟩
  · simp only [rise, ↓reduceIte, pow_zero, one_mul]
    nlinarith [Nat.mul_le_mul_left (3*m) (show 2*(x/2) ≤ x by omega)]
  · have h : rise x ((3*x+1)/2) = 1 := by unfold rise; split <;> omega
    rw [h, pow_one]
    nlinarith [Nat.mul_le_mul_left (3*m) (show 2*((3*x+1)/2) ≤ 3*x+1 by omega)]

theorem Passage.upper (path : Passage A x t d b y) (high : ∀ i, A i → m ≤ i) :
    (2*(3*m))^t * 3^b * y ≤ 3^d*(3*m+1)^t * x := by
  induction path with
  | start => simp
  | @binary t d b y z path move _ ih =>
    calc
      _ = (2*(3*m))^t*3^b*(2*(3*m)*z) := by rw [pow_succ]; ring
      _ ≤ (2*(3*m))^t*3^b*(3^rise y z * (3*m+1)*y) :=
        Nat.mul_le_mul_left _ (upper_step move (high y path.tail))
      _ = 3^rise y z * (3*m+1)*((2*(3*m))^t * 3^b * y) := by ring
      _ ≤ 3^rise y z * (3*m+1)*(3^d*(3*m+1)^t * x) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_add,pow_succ]; ring
  | @ternary t d b y _ _ ih =>
    refine le_trans ?_ ih
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_assoc _ 3]
    exact Nat.mul_le_mul_left _ (by omega)

theorem Passage.lower_rate (path : Passage A x t d b x) (high : ∀ i, A i → m ≤ i)
    (px : 0 < x) (pt : 0 < t)
    (compare : 3^a*(3*m+1)^c < (2*(3*m))^c) :
    a*t+c*b < c*d := by
  have g := Nat.le_of_mul_le_mul_right (path.upper high) px
  have bound := Nat.pow_le_pow_left g c
  by_contra! bad
  have lt := Nat.pow_lt_pow_left compare pt.ne'
  apply not_lt_of_ge bound
  calc
    _ = 3^(c*d) * ((3*m+1)^c)^t := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm d,
        Nat.mul_comm t, pow_mul (3*m+1)]
    _ ≤ 3^(a*t+c*b) * ((3*m+1)^c)^t :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bad)
    _ = (3^a*(3*m+1)^c)^t*3^(b*c) := by
      rw [pow_add, pow_mul, Nat.mul_comm c b, mul_pow]; ring
    _ < ((2*(3*m))^c)^t*3^(b*c) := Nat.mul_lt_mul_of_pos_right lt (by positivity)
    _ = _ := by rw [mul_pow ((2*(3*m))^t) (3^b) c, ← pow_mul, ← pow_mul, Nat.mul_comm t c, pow_mul 3]

theorem above_gap (path : Passage (Live 48) x t d b x) (pt : 0 < t) :
    63*t + 100*b < 100*d :=
  path.lower_rate (m := 512) (fun _ h => h.jump) (by have := path.head.jump; omega)
    pt (by decide +kernel)


end
end Cuts
end ConjectureLab.Collatz
