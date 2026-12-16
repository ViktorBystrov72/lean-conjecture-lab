module

public import ConjectureLab.CollatzDiagonalRadix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The transition from a single rational-base digit

A state stores a shifted odd count h and a nonnegative correction e.
X denotes the unread quotient and z the value on the orbit.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Diagonal

variable {P S H K x y z i j h h' e e' n w a b u d v r X Y : ℕ}

def capacity (b a H K : ℕ) : Prop :=
  2^b + 3^H * (3^b-2^b) + 3^a*K ≤ 2^b*K

theorem has_capacity (q : 3^a < 2^b) (H : ℕ) :
    capacity b a H (2^b + 3^H*(3^b-2^b)) := by
  unfold capacity
  have v := Nat.mul_le_mul_right (2^b + 3^H*(3^b-2^b)) q
  rw [Nat.succ_mul, Nat.add_comm] at v
  exact v

def intercept (b x : ℕ) := 2^b*orbit shortcut b x - 3^oddSteps b x*x

theorem intercept_eq (b x : ℕ) :
    3^oddSteps b x*x + intercept b x = 2^b*orbit shortcut b x :=
  Nat.add_sub_of_le (shortcut_envelope b x).1

theorem intercept_bound (b x : ℕ) : intercept b x ≤ 3^b - 2^b := by
  have p := (shortcut_envelope b x).2
  rw [Nat.mul_succ] at p
  unfold intercept
  omega

theorem intercept_mod (b z : ℕ) : intercept b (z%2^b) = intercept b z := by
  have p := orbit_shortcut_affine b (z / 2^b) (z % 2^b)
  have q := oddSteps_affine b (z / 2^b) (z % 2^b)
  rw [Nat.div_add_mod] at p q
  have s := intercept_eq b z
  rw [p,q] at s
  have t := congrArg (fun v => 3^oddSteps b (z%2^b)*v) (Nat.div_add_mod z (2^b))
  have r := intercept_eq b (z%2^b)
  linarith only [s,r,t]

def inverse (b a H v : ℕ) : Prop := v * (3^a*3^H) ≡ 1 [MOD 2^b]

theorem has_inverse (p : 1 < 2^b) (a H : ℕ) : ∃ v, inverse b a H v := by
  obtain ⟨v,_,e⟩ := Nat.exists_mul_mod_eq_one_of_coprime (Routing.pow32 (a+H) b) p
  refine ⟨v,?_⟩
  unfold inverse Nat.ModEq
  rw [← pow_add, Nat.mul_comm, e, Nat.mod_eq_of_lt p]

def residue (b a v d h e : ℕ) := (v*(3^h*d+3^a*e)) % 2^b

theorem residue_eq (iv : inverse b a H v) (g : 3^H*z = 3^h*X + e)
    (t : 3^a*X = 2^b*Y + d) : residue b a v d h e = z%2^b := by
  have f : 3^a*3^H*z = 2^b*(3^h*Y) + (3^h*d+3^a*e) := by
    rw [mul_assoc,g,mul_add,mul_left_comm (3^a) (3^h),t]
    ring
  have l : 3^h*d + 3^a*e ≡ 3^a*3^H*z [MOD 2^b] := by
    rw [f]
    exact (Nat.mul_add_mod _ _ _).symm
  have u := iv.mul_right z
  rw [Nat.one_mul,Nat.mul_assoc] at u
  exact (l.mul_left v).trans u

def carryNumerator (H u w d h' e : ℕ) := 3^h'*d + 3^u*e + 3^H*w

theorem carry_eq
    (g : 3^H*z = 3^h*X + e) (t : 3^a*X = 2^b*Y + d)
    (p : 3^u*z+w = 2^b*y) (f : h+u=a+h') :
    2^b * (3^H*y) = 2^b*(3^h'*Y) + carryNumerator H u w d h' e := by
  unfold carryNumerator
  calc
    _ = 3^H*(2^b*y) := by ring
    _ = 3^u*(3^H*z) + 3^H*w := by rw [← p]; ring
    _ = 3^(h+u)*X + 3^u*e + 3^H*w := by rw [g,pow_add]; ring
    _ = 3^h'*(3^a*X) + 3^u*e + 3^H*w := by rw [f,pow_add]; ring
    _ = _ := by rw [t]; ring

theorem carry_bound
    (bound : capacity b a H K) (l : d < 2^b) (r : w ≤ 3^b-2^b)
    (k : e < 3^h*K) (f : h+u=a+h') :
    carryNumerator H u w d h' e < 2^b*(3^h'*K) := by
  have v := Nat.mul_le_mul_left (3^h') bound
  have p := Nat.mul_lt_mul_of_pos_left l (by positivity : 0 < 3^h')
  have g := Nat.mul_lt_mul_of_pos_left k (by positivity : 0 < 3^u)
  have z : 3^u*(3^h*K)=3^h'*(3^a*K) := by
    rw [← mul_assoc, mul_comm (3^u),← pow_add,f,pow_add]
    ring
  rw [z] at g
  have m := Nat.mul_le_mul_left (3^H) r
  have j := Nat.le_mul_of_pos_left (3^H*(3^b-2^b)) (by positivity : 0 < 3^h')
  unfold carryNumerator capacity at *
  linarith only [v,p,g,m,j]

structure Frame (H K h e X z : ℕ) : Prop where
  band : h ≤ 2*H
  small : e < 3^h*K
  eq : 3^H*z = 3^h*X + e

theorem frame_next
    (bound : capacity b a H K) (state : Frame H K h e X z)
    (t : 3^a*X = 2^b*Y + d) (l : d < 2^b)
    (p : 3^u*z+w = 2^b*y) (r : w ≤ 3^b-2^b)
    (f : h+u=a+h') (s : h' ≤ 2*H) :
    Frame H K h' (carryNumerator H u w d h' e / 2^b) Y y := by
  have q := carry_eq state.eq t p f
  refine ⟨s,?_,?_⟩
  · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), mul_comm]
    exact carry_bound bound l r state.small f
  apply_fun (fun x => x / 2^b) at q
  change 2^b * (3^H*y) / 2^b =
    (2^b * (3^h'*Y) + carryNumerator H u w d h' e) / 2^b at q
  rw [Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      Nat.mul_add_div (Nat.two_pow_pos _)] at q
  exact q

end ConjectureLab.Collatz.Diagonal
