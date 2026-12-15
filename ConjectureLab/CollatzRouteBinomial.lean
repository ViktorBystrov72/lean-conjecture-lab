module

public import ConjectureLab.CollatzRouteWords
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An elementary uniform bound for a binomial atom
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

theorem central (n : ℕ) : (n+1)*n.centralBinom^2 ≤ 16^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply (Nat.mul_le_mul_left_iff (by positivity : 0 < (n+1)^2)).mp
    calc
      _ = (n+2)*((n+1)*(n+1).centralBinom)^2 := by ring
      _ = ((n+2)*(2*(2*n+1))^2)*n.centralBinom^2 := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ ((n+1)^2*16*(n+1))*n.centralBinom^2 :=
        Nat.mul_le_mul_right _ (by nlinarith only [Nat.zero_le n])
      _ = (n+1)^2*16*((n+1)*n.centralBinom^2) := by ring
      _ ≤ (n+1)^2*16*16^n := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem atom (n k : ℕ) : (n+1)*(n.choose k)^2 ≤ 8*(2^n)^2 := by
  let m := (n+1)/2
  have lower : n ≤ 2*m := by unfold m; omega
  have upper : 4*m ≤ 2*(n+1) := by unfold m; omega
  have c := (Nat.choose_le_choose k lower).trans (Nat.choose_le_centralBinom k m)
  calc
    _ ≤ (2*(m+1))*m.centralBinom^2 :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left c _)
    _ = 2*((m+1)*m.centralBinom^2) := by ring
    _ ≤ 2*16^m := Nat.mul_le_mul_left _ (central m)
    _ = 2*2^(4*m) := by rw [pow_mul]; rfl
    _ ≤ 2*2^(2*(n+1)) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) upper)
    _ = _ := by rw [mul_comm 2 (n+1),pow_mul,pow_succ]; ring

def heads : List Bool → ℕ
  | [] => 0
  | c :: w => if c then heads w + 1 else heads w

theorem width_eq (w : List Bool) : width w = 162*w.length + 2*heads w := by
  induction w with
  | nil => rfl
  | cons c w ih => cases c <;> simp [width,span,heads,ih] <;> omega

theorem count_heads (n k : ℕ) :
    (∑ w ∈ flips n, if heads w = k then (1:ℝ) else 0) = n.choose k := by
  induction n generalizing k with
  | zero =>
    rw [flips,words,sum_singleton]
    cases k <;> simp [heads]
  | succ n ih =>
    unfold flips at *
    rw [sum_cons,Fintype.sum_bool]
    cases k with
    | zero =>
      simp only [heads,Bool.false_eq_true,Nat.succ_ne_zero,↓reduceIte,
        sum_const_zero,ih]
      simp
    | succ k =>
      simp only [heads,ite_true,Bool.false_eq_true,ite_false,Nat.succ.injEq,ih,
        Nat.choose_succ_succ,Nat.cast_add]

end
end ConjectureLab.Collatz.Route
