module

public import ConjectureLab.CollatzSparseWindowInverse
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A simultaneous bit test for all intervening zero runs

Write U for a binary representative of (2/3)^a. An excessive
combined odd length gives U ≡ 2^c U + x+1. Above the n+c
lowest bits, the two sides agree up to a carry of one.
A pair of bit masks tests this condition for all c at once.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

namespace TwoRuns

section

variable {n m g C W B x y U a b c v w j : ℕ}

def mask (v w C : ℕ) : ℕ → ℕ
  | 0 => 2^(C+1)-1
  | j+1 => mask v w C j &&& ((v >>> j) ^^^ (if w.testBit j then 0 else 2^(C+1)-1))

theorem mask_hit (cc : c ≤ C) (eq : v >>> c ≡ w [MOD 2^g]) :
    (mask v w C g).testBit c=true := by
  induction g with
  | zero => simp only [mask,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]; omega
  | succ g ih =>
    have prev := ih (eq.of_dvd (pow_dvd_pow 2 (Nat.le_succ g)))
    have p := congrArg (fun y : ℕ => y.testBit g)
      (show (v >>> c)%2^(g+1)=w%2^(g+1) from eq)
    simp only [Nat.testBit_mod_two_pow,decide_eq_true (Nat.lt_succ_self g),Bool.true_and,
      Nat.testBit_shiftRight] at p
    rw [mask,Nat.testBit_and,prev,Bool.true_and,Nat.testBit_xor,
      Nat.testBit_shiftRight,add_comm g c,p]
    cases hw : w.testBit g <;> simp [show c<C+1 by omega]

def clear (v C g : ℕ) : Bool := decide (mask v v C g ≤ 1 ∧ mask v (v+1) C g ≤ 1)

theorem mask_large (cp : 0 < c) (cc : c ≤ C) (eq : v >>> c ≡ w [MOD 2^g]) :
    1 < mask v w C g := by
  by_contra! small
  have u := Nat.testBit_lt_two_pow (small.trans_lt (Nat.one_lt_pow cp.ne' (by decide : 1<2)))
  rw [mask_hit cc eq] at u
  contradiction

theorem carry (small : x < 2^n)
    (eq : U ≡ 2^c*U+(x+1) [MOD 2^(n+g+c)]) :
    (U >>> n) >>> c ≡ (U >>> n) [MOD 2^g] ∨
      (U >>> n) >>> c ≡ (U >>> n)+1 [MOD 2^g] := by
  have h := congrArg (fun y : ℕ => y / (2^c*2^n))
    (show U%(2^c*2^n*2^g)=(2^c*U+(x+1))%(2^c*2^n*2^g) by
      rw [← pow_add,← pow_add,show c+n+g=n+g+c by omega]
      exact eq)
  rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self] at h
  have z : (2^c*U+(x+1))/(2^c*2^n) = U/2^n ∨
      (2^c*U+(x+1))/(2^c*2^n) = U/2^n+1 := by
    have sm : x+1 ≤ 2^c*2^n := (Nat.succ_le_of_lt small).trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    have lt : U < (U/2^n+1)*2^n := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp
      (Nat.lt_succ_self _)
    have lo : U/2^n ≤ (2^c*U+(x+1))/(2^c*2^n) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      linarith only [Nat.mul_le_mul_left (2^c) (Nat.div_mul_le_self U (2^n)),Nat.zero_le x]
    have hi : (2^c*U+(x+1))/(2^c*2^n) < U/2^n+2 := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      linarith only [Nat.mul_lt_mul_of_pos_left lt (Nat.two_pow_pos c),sm]
    omega
  simp only [Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,Nat.ModEq]
  rw [mul_comm (2^n),h]
  rcases z with p|p
  · exact Or.inl (by rw [p])
  exact Or.inr (by rw [p])

theorem advance (w : Piece x a c) (d : 2^b ∣ orbit shortcut (a+c) x+1)
    (long : B < a+b) (cc : c ≤ C) (bits : B+1=n+g)
    (rep : U ≡ (2*inverse (2^(n+g+C)))^a [MOD 2^(n+g+C)]) :
    U ≡ 2^c*U+(x+1) [MOD 2^(n+g+c)] := by
  let W := 2^(n+g+C)
  let M := 2^(n+g+c)
  have wide : 2^(B+1+c) ∣ W := pow_dvd_pow 2 (by omega)
  have r := congruence w d long (Nat.two_pow_pos _) wide (inverse_ok _)
  have h : coefficient W a ≡ U [MOD W] := (Nat.mod_modEq _ _).trans rep.symm
  have u := r.trans ((h.of_dvd wide).mul_right _)
  rw [bits] at u wide
  have e := u.add_left (2^c*U)
  have low : 2^c ≤ W := Nat.pow_le_pow_right (by decide) (by omega)
  rw [mul_comm (2^c),← mul_add,Nat.add_sub_of_le (by omega)] at e
  have right : W+1 ≡ 1 [MOD M] := Nat.add_modEq_right_iff.mpr wide
  rw [mul_comm (2^c)]
  exact (e.trans (by simpa only [mul_one] using right.mul_left U)).symm

theorem excluded (w : Piece x a c) (zeros : 0 < c)
    (d : 2^b ∣ orbit shortcut (a+c) x+1)
    (size : x < 2^n) (cc : c ≤ C) (bits : B+1=n+g)
    (rep : U ≡ (2*inverse (2^(n+g+C)))^a [MOD 2^(n+g+C)])
    (test : clear (U >>> n) C g=true) :
    a+b ≤ B := by
  rw [clear,decide_eq_true_eq] at test
  by_contra! long
  rcases carry size (advance w d long cc bits rep) with h|h
  · exact (mask_large zeros cc h).not_ge test.1
  exact (mask_large zeros cc h).not_ge test.2

theorem short_first (w : Piece x a c) (zeros : 0 < c)
    (d : 2^b ∣ orbit shortcut (a+c) x+1) (size : x < 2^n)
    (large : 200 ≤ orbit shortcut (a+c) x)
    (short : 317*a+200*n ≤ 200*B) : a+b ≤ B := by
  have v : (b:ℝ) ≤ HeightIncrements.h (orbit shortcut (a+c) x) := by
    simpa using HeightIncrements.length_cost (l:=0) (x:=orbit shortcut (a+c) x) (t:=b)
      (by simpa using Nat.le_of_dvd (Nat.succ_pos _) d)
  apply Nat.cast_le (α:=ℝ) |>.mp
  have u : 317*(a:ℝ)+200*n ≤ 200*B := by exact_mod_cast short
  rw [Nat.cast_add]
  linarith only [v,u,w.drop zeros large, height_le size,Nat.cast_nonneg (α:=ℝ) c]

end
end TwoRuns
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
