module

public import ConjectureLab.CollatzDigitCopies
public import ConjectureLab.CollatzDigitOffset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Occupancy of one residue pair along a finite route

The determinant with a long basis vector has a prescribed residue and
small range. At a fixed determinant, admissible points are spaced by
a full multiple of the long vector.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Real LogTwoThree
open scoped Classical
noncomputable section

variable {p q Z a W b n m P : ℕ}

theorem odds_spec (p : ℕ) :
    0 ≤ diff p (odds p) ∧ diff p (odds p) < log 3 := by
  have l : (3:ℝ)^odds p ≤ 2^p := by exact_mod_cast odds_low p
  have r : (2:ℝ)^p < 3^(odds p+1) := by
    rw [pow_succ']
    exact_mod_cast odds_high p
  have x := log_le_log (by positivity) l
  have y := log_lt_log (by positivity) r
  rw [log_pow,log_pow] at x
  rw [log_pow,log_pow,Nat.cast_add,Nat.cast_one] at y
  unfold diff
  constructor <;> linarith only [x,y]

theorem odds_of_error (l : 0 ≤ diff p q) (r : diff p q < log 3) : odds p = q := by
  obtain ⟨a,b⟩ := odds_spec p
  unfold diff at a b l r
  rcases lt_trichotomy (odds p) q with e|e|e
  · have s : (odds p:ℝ)+1 ≤ q := by exact_mod_cast e
    linarith only [l,b,mul_le_mul_of_nonneg_right s (log_pos (by norm_num : (1:ℝ)<3)).le]
  · exact e
  have s : (q:ℝ)+1 ≤ odds p := by exact_mod_cast e
  linarith only [r,a,mul_le_mul_of_nonneg_right s (log_pos (by norm_num : (1:ℝ)<3)).le]

/-- Either row of a unimodular pair may be the longer one. -/
structure LongRow (Z a W b n m : ℕ) : Prop where
  large : m ≤ Z
  det : Z*b = W*a+1 ∨ W*a = Z*b+1
  error : n*|diff Z a| ≤ 1
  size : 4*m ≤ n

def index (Z a p : ℕ) : ℕ := Z+p*a-Z*odds p

theorem LongRow.index_bounds (z : LongRow Z a W b n m) (l : p ≤ 2*m*Z) :
    index Z a p + Z*odds p = Z+p*a ∧ index Z a p ≤ 3*Z := by
  have k : (p:ℝ) ≤ n*Z := by
    exact_mod_cast l.trans (Nat.mul_le_mul_right _ (show 2*m ≤ n by have := z.size; omega))
  have u : (p:ℝ)*|diff Z a| ≤ Z := by
    apply (mul_le_mul_of_nonneg_right k (abs_nonneg _)).trans
    linarith only [mul_le_mul_of_nonneg_left z.error (Nat.cast_nonneg (α:=ℝ) Z)]
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) p),← abs_mul,abs_le] at u
  have f : ((p:ℝ)*a-Z*odds p)*log 3 =
      Z*diff p (odds p) - p*diff Z a := by unfold diff; ring
  have g : (Z:ℝ) ≤ Z*log 3 := le_mul_of_one_le_right (by positivity)
    (by linarith only [log_three_gt_d9])
  have e : 0 < log 3 := log_pos (by norm_num)
  obtain ⟨wx,wy⟩ := odds_spec p
  have h : (Z:ℝ)*odds p ≤ Z+p*(a:ℝ) := by
    apply le_of_mul_le_mul_right _ e
    linarith only [g,u.2,f,mul_nonneg (Nat.cast_nonneg (α:=ℝ) Z) wx]
  have t : (Z:ℝ)+p*(a:ℝ) ≤ 3*Z+Z*odds p := by
    apply le_of_mul_le_mul_right _ e
    linarith only [g,u.1,f,mul_le_mul_of_nonneg_left wy.le (Nat.cast_nonneg (α:=ℝ) Z)]
  have h' : Z*odds p ≤ Z+p*a := by exact_mod_cast h
  have t' : Z+p*a ≤ 3*Z+Z*odds p := by exact_mod_cast t
  unfold index
  omega

private theorem divided {i j : ℕ} (l : i ≡ j [MOD m]) (g : i/m=j/m) : i=j := by
  change i%m = j%m at l
  rw [← Nat.div_add_mod' i m,g,l,Nat.div_add_mod']

private theorem separate (d : Z*b = W*a+1 ∨ W*a = Z*b+1)
    (u : p ≡ q [MOD m]) (v : odds p ≡ odds q [MOD m])
    (l : p*a+Z*odds q = q*a+Z*odds p) : p ≡ q [MOD Z*m] := by
  have z := ((u.mul_left b).add (v.symm.mul_left W)).mul_left' Z
  have t := congrArg (fun x => W*x) l
  rcases d with e|e
  · have f : Z*(b*p+W*odds q)+q = Z*(b*q+W*odds p)+p := by
      nlinarith only [t,congrArg (fun x => p*x) e,congrArg (fun x => q*x) e]
    have c := z.add_right q
    rw [f] at c
    exact c.add_left_cancel' _
  have f : Z*(b*p+W*odds q)+p = Z*(b*q+W*odds p)+q := by
    nlinarith only [t,congrArg (fun x => p*x) e,congrArg (fun x => q*x) e]
  have c := z.add_right p
  rw [f] at c
  exact (c.add_left_cancel' _).symm

theorem LongRow.unique (z : LongRow Z a W b n m) (l : p ≤ 2*m*Z) (r : q ≤ 2*m*Z)
    (u : p ≡ q [MOD m]) (v : odds p ≡ odds q [MOD m])
    (x : index Z a p/m = index Z a q/m) (y : p/(Z*m)=q/(Z*m)) : p=q := by
  have f := (z.index_bounds l).1
  have g := (z.index_bounds r).1
  have t := (u.mul_right a).add_left Z
  rw [← f,← g] at t
  have e := divided ((v.mul_left Z).add_right_cancel t) x
  exact divided (separate z.det u v (by omega)) y

end
end ConjectureLab.Collatz.ClockLaw
