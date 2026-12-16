module

public import ConjectureLab.CollatzSparseHeightBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An effective polynomial separation constant from the interval theorem

Compress the pointwise estimate into a bound p^D ≤ C(L,D) 2^K whenever
the endpoint violates relative separation. The integer on the right
is explicit even though the locations of the exceptional intervals are
not given. All powers occurring in the statement are symbolic.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid

open Real

noncomputable section

variable {l D k g m x t r p : ℕ}

def maxBits (l p : ℕ) := l+5+16*(Nat.log 2 p+1)

def timeExponent (m g : ℕ) := 39+2*Nat.clog 2 m+(g+1)+overhead m

def polyExponent (m : ℕ) := 42+2*Nat.clog 2 m+overhead m

def polyConstant (l D : ℕ) := ((l+21) * 2^(polyExponent (2*D)))^(2*D)

theorem bits_upper (pp : 0 < p) (l : ℕ) :
    (l:ℝ)+5+16*(log (p:ℝ)/log 2) ≤ maxBits l p := by
  have a : (p:ℝ) ≤ 2^(Nat.log 2 p+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  have b := log_le_log (by positivity) a
  rw [log_pow] at b
  have c := (div_le_iff₀ log_two_pos).mpr b
  unfold maxBits
  push_cast at c ⊢
  linarith only [c]

theorem factor_upper (m g : ℕ) :
    (2:ℝ)^39 * (m:ℝ)^2 * ((7/4)^(g+1) * 2^(overhead m)) ≤ 2^(timeExponent m g) := by
  have a : (m:ℝ) ≤ 2^(Nat.clog 2 m) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  unfold timeExponent
  conv_rhs =>
    rw [mul_comm 2 (Nat.clog 2 m),pow_add,pow_add,pow_add,pow_mul]
    rw [mul_assoc (_ * _) ((2:ℝ)^(g+1))]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) a _) (by positivity))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity))
    (by positivity) (by positivity)

theorem from_real (pp : 0 < p)
    (est : 1 + (p:ℝ)/((l:ℝ)+5+16*(log (p:ℝ)/log 2)) ≤
      2^39 * (m:ℝ)^2 * ((7/4)^(g+1) * 2^(overhead m))) :
    p ≤ maxBits l p * 2^(timeExponent m g) := by
  have pr : (1:ℝ) ≤ p := by exact_mod_cast pp
  have a := div_nonneg (log_nonneg pr) log_two_pos.le
  have pos : 0 < (l:ℝ)+5+16*(log (p:ℝ)/log 2) := by positivity
  have bound := est.trans (factor_upper m g)
  have h := (div_le_iff₀ pos).mp
    ((le_add_of_nonneg_left zero_le_one).trans bound)
  have b := h.trans (mul_le_mul_of_nonneg_left (bits_upper pp l) (by positivity))
  rw [mul_comm] at b
  exact_mod_cast b

theorem bits_square (l : ℕ) (pp : 0 < p) :
    (maxBits l p)^2 ≤ (l+21)^2 * (4*p) := by
  have a : maxBits l p ≤ (l+21)*(Nat.log 2 p+1) := by
    unfold maxBits
    nlinarith only [Nat.zero_le (Nat.log 2 p),Nat.zero_le (l*Nat.log 2 p)]
  exact (Nat.pow_le_pow_left a 2).trans
    ((mul_pow (l+21) (Nat.log 2 p+1) 2).le.trans (Nat.mul_le_mul_left _ (square_log p pp)))

theorem absorb_bits {q : ℕ} (pp : 0 < p) (h : p ≤ maxBits l p * 2^q) :
    p ≤ (l+21)^2 * 2^(2*(q+1)) := by
  have a := Nat.pow_le_pow_left h 2
  rw [mul_pow] at a
  have b := a.trans (Nat.mul_le_mul_right _ (bits_square l pp))
  apply Nat.le_of_mul_le_mul_right _ pp
  rw [← sq]
  exact b.trans_eq (by
    rw [mul_comm 2 (q+1),pow_mul,pow_succ]
    ring)

theorem poly_bound
    (le : (2*D)*g ≤ k+(2*D))
    (h : p ≤ maxBits l p * 2^(timeExponent (2*D) g)) (pp : 0 < p) :
    p^D ≤ polyConstant l D * 2^k := by
  have a := Nat.pow_le_pow_left (absorb_bits pp h) D
  unfold polyConstant
  rw [mul_pow,← pow_mul,← pow_mul] at a
  rw [mul_pow,← pow_mul,mul_assoc,← pow_add]
  apply a.trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by decide)
  unfold timeExponent polyExponent
  nlinarith only [le]

theorem Intervals.translated_polynomial (input : Intervals) (pd : 0 < D) (pl : 0 < l)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p) (e : Description l k x t)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    p^D ≤ polyConstant l D * 2^k := by
  let m := 2*D
  have pm : 0 < m := by unfold m; omega
  let g := k/m+1
  have cap : k ≤ m*g := by
    rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul pm).mp (Nat.lt_succ_self (k/m))).le
  have le : m*g ≤ k+m := by
    unfold g
    rw [Nat.mul_succ,mul_comm m]
    exact Nat.add_le_add_right (Nat.div_mul_le_self k m) _
  have h := input.translated_near pm pl g cap px pp len e fail
  exact poly_bound le (from_real pp h) pp

theorem Intervals.polynomial (input : Intervals) (pd : 0 < D) (pl : 0 < l)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Blocks l k x t) (allow : (¬Short l x t) ∨ 2*3^l < x)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    p^D ≤ polyConstant l D * 2^k :=
  input.translated_polynomial pd pl px pp len
    (e.describe (no_short_of_failure pp len allow fail)) fail

theorem Intervals.separation (input : Intervals) (pd : 0 < D) (pl : 0 < l)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Blocks l k x t) (allow : (¬Short l x t) ∨ 2*3^l < x)
    (long : polyConstant l D * 2^k < p^D) :
    Separated p r x (orbit shortcut t x) (oddSteps t x) := by
  by_contra fail
  exact long.not_ge (input.polynomial pd pl px pp len e allow fail)

def fullConstant (l D : ℕ) := max (polyConstant l D) ((2*3^l)^D)

/-- Very close endpoints under the unrestricted constant force an
exact period at the original source, including the short-repeat case. -/
theorem Intervals.near_period (input : Intervals) (pd : 0 < D) (pl : 0 < l)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p) (e : Blocks l k x t)
    (long : fullConstant l D * 2^k < p^D)
    (near : DyadicNear p r x (orbit shortcut t x)) :
    orbit shortcut t x = 2^r*x ∧ ∃ b, 0 < b ∧ b ≤ l ∧ orbit shortcut b x = x := by
  have h : Short l x t := by
    by_contra av
    have bound : polyConstant l D * 2^k < p^D :=
      (Nat.mul_le_mul_right _ (le_max_left _ _)).trans_lt long
    rcases input.separation pd pl px pp len e (.inl av) bound with bad|bad
    · exact bad.2.not_ge near.1
    exact bad.2.not_ge near.2
  have lim : (2*3^l)^D < p^D :=
    ((le_max_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos k))).trans_lt long
  have lt : 2*3^l < p := lt_of_not_ge (fun bad => lim.not_ge (Nat.pow_le_pow_left bad _))
  have one : 1 ≤ p^15 := Nat.pow_pos pp
  have close : 2^r*x ≤ 2*orbit shortcut t x := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*p^15 by positivity)
    nlinarith only [near.1,Nat.mul_le_mul_right (2^r*x) one,Nat.zero_le (p^15*(2^r*x))]
  have small : 2^r*x < 32*p^15 :=
    ((close.trans (Nat.mul_le_mul_left 2 (h.endpoint_bound px))).trans_lt lt).trans_le
      ((Nat.le_pow (by decide : 0 < 15)).trans (Nat.le_mul_of_pos_left _ (by decide)))
  have eq : orbit shortcut t x = 2^r*x := by
    rcases lt_trichotomy (orbit shortcut t x) (2^r*x) with lo|eq|hi
    · nlinarith only [near.1,small,Nat.mul_le_mul_left (32*p^15) (Nat.succ_le_of_lt lo)]
    · exact eq
    nlinarith only [near.2,small,Nat.mul_le_mul_left (32*p^15) (Nat.succ_le_of_lt hi)]
  obtain ⟨b,pb,bl,back⟩ := h.tail_period
  rw [eq] at back
  refine ⟨eq,b,pb,bl,?_⟩
  rw [← orbit_shortcut_prepend_twos r b x,add_comm r b,shortcut_orbit_add,back]
  exact orbit_shortcut_prepend_twos r 0 x

end
end ConjectureLab.Collatz.Sparse.HeightGrid
