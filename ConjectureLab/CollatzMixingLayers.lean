module

public import ConjectureLab.CollatzMixingDouble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An energy bound that can be iterated

At level j hold the error below 2j/3^H. When N digits
are added, take enough odd positions so their squared
attenuation pays for N+H ternary digits.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Mixing
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

open Positions Frontier

variable {b c d a k m N H j s t : ℕ} {z : ℂ} {S U : Sample}

def error (H j : ℕ) := 2*(j:ℝ)/3^H

theorem error_bound (h : d+j+1 ≤ H) : error H j ≤ 1/3^(d+1) := by
  have g (k : ℕ) : 2*k+1 ≤ 3^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have q : 2*j*3^(d+1) ≤ 3^H := by
    apply (Nat.mul_le_mul_right _ (show 2*j ≤ 3^j by have := g j; omega)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  unfold error
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast q

theorem error_one (h : j < H) : error H j ≤ 1 :=
  (error_bound (d := 0) (by omega)).trans (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))

theorem attenuate (e : N+H+2*j ≤ m*(2*j)) :
    ((2:ℝ)/3^m)^(2*j)*3^N ≤ 1/3^H := by
  have p := small_power e
  push_cast at p
  apply (mul_le_mul_of_nonneg_right p (by positivity : 0 ≤ (3:ℝ)^N)).trans
  rw [pow_add]
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity),one_mul]

theorem add_error {w : ℝ} (l : k < H) (wn : 0 ≤ w) (p : w ≤ 1/3^H) :
    (1+w)*(1+error H k) ≤ 1+error H (k+1) := by
  have q := mul_le_mul_of_nonneg_left (error_one l) wn
  have g : error H (k+1) = error H k + 2*(1/3^H) := by
    unfold error
    push_cast
    ring
  rw [g]
  linarith only [q,p]

theorem add_layer (f : Bound S t b c m) (q : First U)
    (g : Flat U a (error H k)) (l : k < H)
    (hb : 0<b) (depth : d ≤ a) (precision : N+a ≤ c)
    (gain : N+H+2*j ≤ m*(2*j)) (s : ℕ) :
    Flat (join (packet S t j) U s d) (N+a) (error H (k+1)) := by
  intro z e
  apply (raise f q hb depth precision s j e).trans
  have r := e.shift s
  rw [pow_add 3 N] at r
  exact (mul_le_mul_of_nonneg_left (g (r.lower (by positivity : 0<(3:ℕ)^N)))
    (by positivity)).trans (add_error l (by positivity) (attenuate gain))

/-- Choose a decay parameter m after fixing the number of new
digits N and the desired safety margin H. -/
theorem choose_sample (p : 0<j) (h : N+H+2^(j+1) ≤ b) :
    ∃ m c S, j*N ≤ c ∧ N+H+loss j ≤ m*loss j ∧
      Bound S ((j+1)*3^b) b c m := by
  let R := loss j
  have l : 2^j ≤ R := loss_large p
  have u := (Nat.two_pow_pos j).trans_le l
  let m := (N+H)/R+2
  have v : m*R ≤ N+H+2*R := by
    unfold m
    rw [add_mul,mul_comm _ R]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have w : N+H+R ≤ m*R := by
    have := Nat.mod_lt (N+H) u
    have := Nat.mod_add_div (N+H) R
    unfold m
    rw [add_mul,mul_comm _ R]
    omega
  have q : R+2=2^(j+1) := loss_eq j
  have hh := Nat.mul_le_mul_left j h
  have h2 := Nat.le_mul_of_pos_left (2^(j+1)) p
  have r : 2^j*m ≤ b := by
    unfold m
    rw [mul_add,← pow_succ]
    have := (Nat.mul_le_mul_right ((N+H)/R) l).trans (Nat.mul_div_le _ _)
    omega
  obtain ⟨c,S,e,f⟩ := sample j b m r
  refine ⟨m,c,S,?_,w,f⟩
  rw [← q] at e
  linarith only [e,v,h,hh,h2,q,Nat.zero_le j,Nat.zero_le (j*H)]

end
end Mixing
end ConjectureLab.Collatz
