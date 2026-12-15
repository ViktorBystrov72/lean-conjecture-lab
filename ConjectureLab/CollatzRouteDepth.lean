module

public import ConjectureLab.CollatzRouteProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A logarithmic number of doublings in the bit length of the precision
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

theorem readout_depth (p : 128 ≤ b) (j : ℕ) :
    readout (10*(2^j*b)) ≤ 4+j+readout b := by
  have h : 10*(2^j*b) < 2^(4+j+(b.log2+1)) := by
    rw [pow_add,pow_add]
    have v : 10*2^j ≤ 2^4*2^j := Nat.mul_le_mul_right _ (by decide)
    rw [← mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by positivity))
      (Nat.mul_le_mul_right _ v)
  have := (Nat.log2_lt (by positivity)).mpr h
  unfold readout
  omega

theorem square_bound (t : ℕ) (p : 4 ≤ t) : t^2 ≤ 2^t := by
  induction t, p using Nat.le_induction with
  | base => decide
  | succ d hd ih => rw [pow_succ 2]; nlinarith

def rounds (J t b : ℕ) := J*(t+((readout b).log2+1))

theorem depth_bound (p : 128 ≤ b) (J : ℕ) (q : 4 ≤ t) :
    readout (10*(2^rounds J t b*b)) ≤ (2*J+2)*t*readout b := by
  apply (readout_depth p _).trans
  let L := readout b
  have a : 4 ≤ L := readout_min _
  have h : L.log2+1 ≤ t*L := by have := Nat.log2_le_self L; nlinarith
  have s : t+(L.log2+1) ≤ 2*(t*L) := by nlinarith
  have u := Nat.mul_le_mul_left J s
  change 4 + J*(t+(L.log2+1)) + L ≤ (2*J+2)*t*L
  nlinarith

variable (a : Rates)

theorem Rates.sufficient (p : 128 ≤ b) {J t : ℕ} (q : 4 ≤ t)
    (hj : 2 ≤ a.factor^J) (ht : 2*J+2 ≤ a.κ*t) :
    (readout (10*(2^rounds J t b*b)):ℝ) ≤ a.κ * a.factor^rounds J t b := by
  let L := readout b
  let k := L.log2+1
  have pk := a.κpos
  have h : (L:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_log2_self (n := L)).le
  have g : (t:ℝ)^2 ≤ 2^t := by exact_mod_cast square_bound t q
  calc
    _ ≤ (2*J+2:ℝ)*t*L := by exact_mod_cast depth_bound p J q
    _ ≤ (a.κ*t)*t*L := by gcongr
    _ = a.κ*((t:ℝ)^2*L) := by ring
    _ ≤ a.κ*(2^t*2^k) := by gcongr
    _ = a.κ*2^(t+k) := by rw [← pow_add]
    _ ≤ a.κ*(a.factor^J)^(t+k) := by gcongr
    _ = _ := by rw [← pow_mul]; rfl

theorem overhead (i J t b : ℕ) :
    2^(i+1+rounds J t b)*b ≤ 2^(i+1+J*(t+1))*b*(readout b)^J := by
  have q := readout_min b
  have d := Nat.log2_self_le (show readout b ≠ 0 by omega)
  rw [show i+1+rounds J t b = (i+1+J*(t+1)) + (readout b).log2*J by
    unfold rounds; ring, pow_add,pow_mul,mul_right_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d J)

end
end ConjectureLab.Collatz.Route
