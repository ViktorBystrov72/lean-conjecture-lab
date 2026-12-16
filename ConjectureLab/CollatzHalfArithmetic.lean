module

public import ConjectureLab.CollatzHalfDefect
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Separation in whole bits

These inequalities suffice for the odd-defect argument. Uppercase X, Y,
T and Z stand for the integer binary logarithms of x, y, t and z.
The first mismatch may have either sign.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Half

/-- Four successive blocks have clock increments s, t, s', t'.
The first block has a long prefix ending at a low input.
The two bounds involving F come from the two half-laps.
The last bound applies the growth inequality to the complement of
the first block. All logarithms are rounded down. -/
theorem separation {n F a b k A B s t s' t' X Y T Z : ℕ}
    (hn : n = 68764022656) (hf : F = 108988397308) (ab : a+b = n)
    (sum : s+t+(s'+t') = F+F+1)
    (As : A ≤ s) (As' : A ≤ s') (bt : b ≤ t) (bB : b ≤ B)
    (long : 8600000000 ≤ k) (cost : 12*(X+a)+7*k ≤ 12*A+1500)
    (high : A ≤ max X Y) (other : B ≤ max T Z)
    (first : s+t+Y ≤ F+X+1) (second : t+s'+Z ≤ F+T+1)
    (rest : 12*(s+T)+19*(n+n) ≤ 12*(F+F+1+X)+19*a+11) :
    X < Y ∧ T < Z ∧ a ≤ b ∧ t < t' ∧ t+(s'-A) < t'-t ∧
    ∃ j : ℕ, j+F+1 ≤ (t'-t)+(s+t) ∧ (j+(s-A)+1)+(t+s') ≤ F ∧
      2*(t'-t)+2*X+3 ≤ j+F := by
  have drift : X+a+5000000000 ≤ A := by omega
  clear cost long
  have y : A ≤ Y := by omega
  clear high
  have short : a ≤ 31000000000 := by omega
  have height : T+(s-A) ≤ 14000000000 := by omega
  clear rest
  have z : b ≤ Z := by omega
  clear other bB
  have ordered : t < t' := by omega
  have gap : t+s'+(s-A)+1 ≤ F := by omega
  refine ⟨by omega,by omega,by omega,ordered,by omega,F-(t+s'+(s-A)+1),?_⟩
  exact ⟨by omega,by omega,by omega⟩

/-- Convert the first half-lap bound into the first small error. -/
theorem scaled_left {j F Q m x y : ℕ} (bits : j+F+1 ≤ Q+m)
    (upper : 2^m*y < 2^(F+1)*x) : 2^j*y ≤ 2^Q*x := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
  calc
    _ = 2^j*(2^m*y) := by rw [Nat.mul_left_comm]
    _ ≤ 2^j*(2^(F+1)*x) := Nat.mul_le_mul_left _ upper.le
    _ = 2^(j+F+1)*x := by rw [← mul_assoc,← pow_add,← Nat.add_assoc]
    _ ≤ 2^(Q+m)*x := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bits)
    _ = _ := by rw [pow_add,mul_assoc,Nat.mul_left_comm]

/-- Convert the second half-lap bound into the other small error. -/
theorem scaled_right {j F R m t z : ℕ} (bits : (j+R+1)+m ≤ F)
    (lower : 2^F*t < 2^m*z) : 2^(j+R)*t+t ≤ z := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos m)
  calc
    _ ≤ 2^m*(2^(j+R)*t+2^(j+R)*t) := Nat.mul_le_mul_left _
      (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) _)
    _ = 2^(j+R+1+m)*t := by rw [pow_add _ _ m,pow_succ]; ring
    _ ≤ 2^F*t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bits)
    _ ≤ _ := lower.le

theorem scaled_small {j F Q x n : ℕ} (bits : 2*Q+2*Nat.log 2 x+3 ≤ j+F)
    (power : 2^F < 3^n) : 2*(2^Q*x)^2 < 2^j*3^n := by
  calc
    _ ≤ 2*(2^Q*2^(Nat.log 2 x+1))^2 := Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
        (Nat.lt_pow_succ_log_self (by decide) x).le) _)
    _ = 2^(2*Q+2*Nat.log 2 x+3) := by
      rw [← pow_add,← pow_mul,← pow_succ']
      congr 1
      omega
    _ ≤ 2^(j+F) := Nat.pow_le_pow_right (by decide) bits
    _ < _ := by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left power (Nat.two_pow_pos _)

end ConjectureLab.Collatz.Returns.Half
