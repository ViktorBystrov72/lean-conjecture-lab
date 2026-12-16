module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An odd defect for two opposite pairs of matching exponent blocks

This part is entirely integral. The parameter j is a number of whole
bits of separation. None of the powers has to be expanded.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Half

variable {a b B P R Q j x y t z h k : ℕ}

/-- The signed defect after cancelling the common factors. -/
def defect (a b C Q x h k : ℕ) : ℤ :=
  ((3^(b-a)*k^2 : ℕ) : ℤ) - ((2^(Q-C)*x*h : ℕ) : ℤ)

theorem defect_odd {C : ℕ} (qc : C < Q) (ko : k%2 = 1) :
    defect a b C Q x h k % 2 = 1 := by
  have l : (3^(b-a)*k^2)%2 = 1 := by
    rw [Nat.mul_mod,Nat.pow_mod,Nat.pow_mod k,ko]
    simp
  have r : 2 ∣ 2^(Q-C)*x*h :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_pow_self _ (Nat.sub_pos_of_lt qc).ne') _) _
  unfold defect
  omega

private theorem difference {L R A F G : ℕ} (h : A*L+F = A*R+G) :
    (A:ℤ)*((L:ℤ)-R) = (G:ℤ)-F := by
  have w : (A:ℤ)*L+F = A*R+G := by exact_mod_cast h
  linarith only [w]

private theorem absolute_error {A F G : ℕ} {D : ℤ} (e : (A:ℤ)*D = (G:ℤ)-F) :
    A * D.natAbs ≤ max F G := by
  have v := congrArg Int.natAbs e
  rw [Int.natAbs_mul,Int.natAbs_natCast] at v
  rw [v]
  omega

private theorem error_term {i : ℕ} (qc : B+P ≤ Q)
    (bound : 2^(j+R)*t ≤ 2^B*k) (l : i ≤ P+R) :
    2^j*(2^(Q-(B+P))*x*(2^i*t)) ≤ 2^Q*x*k := by
  have e : 2^Q = 2^(Q-(B+P))*(2^B*2^P) := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel qc]
  calc
    _ ≤ 2^j*(2^(Q-(B+P))*x*(2^(P+R)*t)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) l)))
    _ = 2^(Q-(B+P))*x*2^P*(2^(j+R)*t) := by rw [pow_add,pow_add]; ring
    _ ≤ 2^(Q-(B+P))*x*2^P*(2^B*k) := Nat.mul_le_mul_left _ bound
    _ = _ := by rw [e]; ring

/-- The exact signed identity for 3^a D. Both terms on the right are
nonnegative before subtraction. P and R are the positive and negative
parts of the first mismatch. -/
theorem defect_identity (ba : a ≤ b) (qc : B+P ≤ Q)
    (e₁ : 3^a*h + 2^R*t = 2^P*z) (e₂ : 3^b*k + y = 2^Q*x)
    (e₃ : z = 2^B*k+t) :
    ((3^a:ℕ):ℤ)*defect a b (B+P) Q x h k =
      ((2^(Q-(B+P))*x*(2^R*t):ℕ):ℤ) - ((y*k+2^(Q-(B+P))*x*(2^P*t):ℕ):ℤ) := by
  let v := 2^(Q-(B+P))*x
  have vc : v*2^(B+P) = 2^Q*x := by
    unfold v
    rw [Nat.mul_right_comm,← pow_add,Nat.sub_add_cancel qc]
  have bal : 3^a*h+2^R*t = 2^(B+P)*k+2^P*t := by rw [e₁,e₃,pow_add]; ring
  have eq : 3^a*(3^(b-a)*k^2) + (y*k+v*(2^P*t)) =
      3^a*(v*h) + v*(2^R*t) := by
    calc
      _ = (3^b*k+y)*k + v*(2^P*t) := by
        rw [← mul_assoc,← pow_add,Nat.add_sub_of_le ba]
        ring
      _ = v*(2^(B+P)*k+2^P*t) := by rw [e₂,← vc]; ring
      _ = _ := by rw [← bal]; ring
  exact difference eq

/-- Clear both error denominators. The bound even allows P and R
to be positive simultaneously. -/
theorem defect_bound (ba : a ≤ b) (qc : B+P ≤ Q)
    (e₁ : 3^a*h + 2^R*t = 2^P*z) (e₂ : 3^b*k + y = 2^Q*x)
    (e₃ : z = 2^B*k+t) (sy : 2^j*y ≤ 2^Q*x) (st : 2^(j+R)*t+t ≤ z) :
    2^j*3^(a+b)*(defect a b (B+P) Q x h k).natAbs ≤ 2*(2^Q*x)^2 := by
  have eq := defect_identity ba qc e₁ e₂ e₃
  have lo : 2^(j+R)*t ≤ 2^B*k := Nat.le_of_add_le_add_right (e₃ ▸ st)
  have first : 2^j*(y*k) ≤ 2^Q*x*k := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ sy
  have err : 2^j*(3^a*(defect a b (B+P) Q x h k).natAbs) ≤ 2*(2^Q*x)*k := by
    apply (Nat.mul_le_mul_left (2^j) (absolute_error eq)).trans
    rw [← Nat.mul_max_mul_left]
    apply max_le
    · rw [Nat.mul_add,mul_assoc 2,two_mul]
      exact Nat.add_le_add first (error_term qc lo (Nat.le_add_right _ _))
    have v₀ := error_term (x:=x) qc lo (Nat.le_add_left R P)
    rw [mul_assoc 2,two_mul]
    exact v₀.trans (Nat.le_add_right _ _)
  calc
    _ = 3^b*(2^j*(3^a*(defect a b (B+P) Q x h k).natAbs)) := by rw [pow_add]; ring
    _ ≤ 3^b*(2*(2^Q*x)*k) := Nat.mul_le_mul_left _ err
    _ = 2*(2^Q*x)*(3^b*k) := by ring
    _ ≤ 2*(2^Q*x)*(2^Q*x) := Nat.mul_le_mul_left _ ((Nat.le_add_right _ _).trans_eq e₂)
    _ = _ := by ring

/-- If both relative errors are small enough, the defect is simultaneously
odd and of absolute value strictly below one. -/
theorem no_defect (ba : a ≤ b) (qc : B+P < Q) (ko : k%2 = 1)
    (e₁ : 3^a*h + 2^R*t = 2^P*z) (e₂ : 3^b*k + y = 2^Q*x)
    (e₃ : z = 2^B*k+t) (sy : 2^j*y ≤ 2^Q*x) (st : 2^(j+R)*t+t ≤ z)
    (small : 2*(2^Q*x)^2 < 2^j*3^(a+b)) : False := by
  have ne : defect a b (B+P) Q x h k ≠ 0 := by
    intro zero
    have odd := defect_odd (a:=a) (b:=b) (x:=x) (h:=h) qc ko
    rw [zero] at odd
    contradiction
  have bound := defect_bound ba qc.le e₁ e₂ e₃ sy st
  exact small.not_ge ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ne)).trans bound)

end ConjectureLab.Collatz.Returns.Half
