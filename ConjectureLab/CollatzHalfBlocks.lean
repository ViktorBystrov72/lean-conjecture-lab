module

public import ConjectureLab.CollatzHeightRun
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-!
# Subtracting opposite blocks

The two division clocks agree through the penultimate exponent.
Consequently the accumulated affine terms agree even at the last
output. Their difference has an exact dyadic divisor.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Half

variable {Y T : ℕ → ℕ} {i j a b n : ℕ}

/-- Total number of halvings on a block of a odd transitions. -/
def clock (T : ℕ → ℕ) (i a : ℕ) := T (i+a)-T i

def digit (T : ℕ → ℕ) (i : ℕ) := clock T i 1

theorem clock_zero (T : ℕ → ℕ) (i : ℕ) : clock T i 0 = 0 := by simp [clock]

theorem clock_le (r : Run Y T) (i a : ℕ) : T i ≤ T (i+a) :=
  r.inc.monotone (Nat.le_add_right _ _)

theorem clock_min (r : Run Y T) (i a : ℕ) : a ≤ clock T i a := by
  have h := r.inc.add_le_nat a i
  unfold clock
  rw [Nat.add_comm a i] at h
  omega

theorem clock_add (r : Run Y T) (i a b : ℕ) :
    clock T i (a+b) = clock T i a + clock T (i+a) b := by
  have := clock_le r i a
  have := clock_le r (i+a) b
  unfold clock
  rw [← Nat.add_assoc]
  omega

theorem clock_step (r : Run Y T) (i a : ℕ) :
    clock T i (a+1) = clock T i a + digit T (i+a) := clock_add r i a 1

theorem clock_tail (r : Run Y T) (l : b ≤ a) (i : ℕ) :
    clock T i b + (a-b) ≤ clock T i a := by
  have h := clock_add r i b (a-b)
  rw [Nat.add_sub_of_le l] at h
  exact (Nat.add_le_add_left (clock_min r (i+b) (a-b)) _).trans_eq h.symm

/-- Two blocks agree up to the last letter and differ there. -/
structure Block (T : ℕ → ℕ) (i j a : ℕ) : Prop where
  pos : 0 < a
  same : ∀ b < a, clock T i b = clock T j b
  diff : clock T i a ≠ clock T j a

def base (T : ℕ → ℕ) (i j a : ℕ) := min (clock T i a) (clock T j a)

theorem Block.symm (b : Block T i j a) : Block T j i a :=
  ⟨b.pos,fun k h => (b.same k h).symm,b.diff.symm⟩

theorem Block.of_digits (r : Run Y T) (p : 0 < a)
    (pre : ∀ b, b+1 < a → digit T (i+b) = digit T (j+b))
    (last : digit T (i+(a-1)) ≠ digit T (j+(a-1))) : Block T i j a := by
  have same (b : ℕ) (l : b < a) : clock T i b = clock T j b := by
    induction b with
    | zero => rw [clock_zero,clock_zero]
    | succ b ih => rw [clock_step r,clock_step r,ih (by omega),pre b l]
  refine ⟨p,same,?_⟩
  have s := same (a-1) (by omega)
  have m := clock_step r i (a-1)
  have v := clock_step r j (a-1)
  rw [Nat.sub_add_cancel p] at m v
  omega

theorem clock_edge (r : Run Y T) (i a : ℕ) :
    2^clock T i (a+1)*Y (i+(a+1)) = 2^clock T i a*(3*Y (i+a)+1) := by
  rw [clock_step r,pow_add,mul_assoc,← Nat.add_assoc]
  exact congrArg (fun y => 2^clock T i a*y) (r.edge (i+a)).symm

theorem expansion (r : Run Y T) (i a : ℕ) :
    3^a*Y i ≤ 2^clock T i a*Y (i+a) := by
  induction a with
  | zero => simp [clock_zero]
  | succ a ih =>
    rw [pow_succ',mul_assoc,clock_edge r,mul_add,mul_one,mul_left_comm _ 3]
    exact (Nat.mul_le_mul_left _ ih).trans (Nat.le_add_right _ _)

theorem cancel_prefix (r : Run Y T)
    (same : ∀ b < a, clock T i b = clock T j b) :
    3^a*Y j + 2^clock T i a*Y (i+a) = 3^a*Y i + 2^clock T j a*Y (j+a) := by
  induction a with
  | zero => simp [clock_zero,add_comm]
  | succ a ih =>
    have d := ih (fun b h => same b (by omega))
    rw [same a (by omega)] at d
    rw [pow_succ',clock_edge r,clock_edge r,same a (by omega)]
    calc
      _ = 3*(3^a*Y j + 2^clock T j a*Y (i+a)) + 2^clock T j a := by ring
      _ = _ := by rw [d]; ring

private theorem opposite_parity {h x y s t : ℕ}
    (o : x%2 = 1) (v : y%2 = 1) (diff : s ≠ t)
    (e : 3^a*h + 2^(s-min s t)*x = 2^(t-min s t)*y) : h%2 = 1 := by
  have z : (3^a*h)%2 = h%2 := by
    rw [Nat.mul_mod,Nat.pow_mod]
    simp
  rcases lt_or_gt_of_ne diff with l|l
  · rw [min_eq_left l.le,Nat.sub_self,pow_zero,one_mul] at e
    have f : 2 ∣ 2^(t-s)*y := dvd_mul_of_dvd_left
      (dvd_pow_self _ (Nat.sub_pos_of_lt l).ne') _
    omega
  rw [min_eq_right l.le,Nat.sub_self,pow_zero,one_mul] at e
  have f : 2 ∣ 2^(s-t)*x := dvd_mul_of_dvd_left
    (dvd_pow_self _ (Nat.sub_pos_of_lt l).ne') _
  omega

/-- Exact quotient and reduced affine equation, in either orientation
with the smaller input first. -/
theorem Block.factor (w : Block T i j a) (r : Run Y T) (l : Y i ≤ Y j) :
    ∃ h : ℕ, h%2 = 1 ∧ Y j = 2^base T i j a*h + Y i ∧
      3^a*h + 2^(clock T i a-base T i j a)*Y (i+a) =
        2^(clock T j a-base T i j a)*Y (j+a) := by
  let A := base T i j a
  have s : A ≤ clock T i a := min_le_left _ _
  have t : A ≤ clock T j a := min_le_right _ _
  have eq := cancel_prefix r w.same
  have d : 2^A ∣ 3^a*(Y j-Y i) := by
    rw [Nat.mul_sub,show 3^a*Y j - 3^a*Y i =
      2^clock T j a*Y (j+a) - 2^clock T i a*Y (i+a) by omega]
    exact Nat.dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow 2 t) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 s) _)
  obtain ⟨h,e⟩ := ((show Nat.Coprime 2 3 by decide).pow A a).dvd_of_dvd_mul_left d
  have rel : Y j = 2^A*h+Y i := by rw [← e,Nat.sub_add_cancel l]
  have f : 3^a*h + 2^(clock T i a-A)*Y (i+a) = 2^(clock T j a-A)*Y (j+a) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos A)
    rw [mul_add,← mul_assoc _ (2^_),← pow_add,Nat.add_sub_of_le s,
      ← mul_assoc _ (2^_),← pow_add,Nat.add_sub_of_le t,mul_left_comm]
    rw [rel,mul_add] at eq
    omega
  exact ⟨h,opposite_parity (r.odd _) (r.odd _) w.diff f,rel,f⟩

theorem Block.height (w : Block T i j a) (r : Run Y T) :
    base T i j a ≤ max (Nat.log 2 (Y i)) (Nat.log 2 (Y j)) := by
  have bound {i j : ℕ} (v : Block T i j a) (l : Y i ≤ Y j) :
      base T i j a ≤ Nat.log 2 (Y j) := by
    obtain ⟨h,o,e,_⟩ := v.factor r l
    apply (Nat.le_log_iff_pow_le (by decide) (by have := r.odd j; omega)).mpr
    exact (Nat.le_mul_of_pos_right _ (by omega : 0 < h)).trans ((Nat.le_add_right _ _).trans_eq e.symm)
  rcases le_total (Y i) (Y j) with l|l
  · exact (bound w l).trans (le_max_right _ _)
  have h := bound w.symm l
  rw [base,min_comm] at h
  exact h.trans (le_max_left _ _)

end ConjectureLab.Collatz.Returns.Half
