module

public import ConjectureLab.CollatzTritError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tilted records and a finite test for sparse starts

The logarithmic slope is tilted by one part in 100000.
The actual membership test uses integer powers only.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Carrier

open Finset Real Periods Joint ResidueBounds
noncomputable section

variable {x i j t n : ℕ}

theorem log_floor : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith only [h]

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

def cutoff : ℕ := 2^20

def tilt (x t : ℕ) : ℝ := gap t (oddSteps t x) - t * log 2 / 100000

/-- A deadline of ceil((num/den) log₂(x/cutoff)). Scaling both fields
by a common factor allows the same two-bit border estimate throughout. -/
structure Rate where
  num : ℕ
  den : ℕ
  base : 3 ≤ den
  lower : den ≤ num
  upper : num ≤ 2 * den

def original : Rate := ⟨4,3,by decide,by decide,by decide⟩
def clipped : Rate := ⟨43,32,by decide,by decide,by decide⟩
def doubled : Rate := ⟨6,3,by decide,by decide,by decide⟩

variable {w : Rate}

theorem Rate.pos (w : Rate) : 0 < w.num := by
  have := w.base
  have := w.lower
  omega

theorem Rate.stride (w : Rate) (i : ℕ) :
    (5/2) * (i:ℝ) * log 2 ≤
      w.den * (i:ℝ) * log 2 - w.num * (i * log 2 / 100000) := by
  have a : (3:ℝ) ≤ w.den := by exact_mod_cast w.base
  have b : (w.num:ℝ) ≤ 2 * w.den := by exact_mod_cast w.upper
  have l : (5/2:ℝ) ≤ w.den - (w.num:ℝ) / 100000 := by linarith only [a,b]
  have u := mul_le_mul_of_nonneg_right l
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) i) log_two_pos.le)
  linarith only [u]

def Fits (x j : ℕ) (w : Rate := original) : Prop :=
  w.den * (j:ℝ) * log 2 + w.num * log cutoff < w.num * log x

/-- Even starts pass immediately. An odd start needs a positive
tilted crossing at length j+1 within its allotted budget. -/
def Pass (x : ℕ) (w : Rate := original) : Prop :=
  x % 2 = 0 ∨ ∃ j, 0 < tilt x (j+1) ∧ Fits x j w

def Member (x : ℕ) (w : Rate := original) : Prop := 0 < x ∧ ¬Pass x w

def Record (x t : ℕ) : Prop := ∀ i ≤ t, tilt x i ≤ tilt x t

theorem tilt_zero (x : ℕ) : tilt x 0 = 0 := by simp [tilt,gap,oddSteps]

theorem tilt_add (x i j : ℕ) :
    tilt x (i+j) = tilt x i + tilt (orbit shortcut i x) j := by
  unfold tilt
  rw [oddSteps_add,gap_add,Nat.cast_add]
  ring

theorem tilt_form (x i : ℕ) :
    100000 * tilt x i = LogTwoThree.diff (99999*i) (100000*oddSteps i x) := by
  unfold tilt gap LogTwoThree.diff
  push_cast
  ring

theorem tilt_ne (x : ℕ) (p : 0 < t) : tilt x t ≠ 0 := by
  intro e
  have h := LogTwoThree.uniform_bound (by omega : 0 < 99999*t) (100000*oddSteps t x)
  rw [← tilt_form,e,mul_zero,abs_zero,mul_zero] at h
  norm_num at h

theorem tilt_pos_iff (x t : ℕ) :
    0 < tilt x t ↔ (3:ℕ)^(100000*oddSteps t x) < 2^(99999*t) := by
  have h := tilt_form x t
  rw [LogTwoThree.diff,← log_pow,← log_pow] at h
  have b : 0 < tilt x t ↔ log ((3:ℝ)^(100000*oddSteps t x)) < log ((2:ℝ)^(99999*t)) := by
    constructor <;> intro a <;> linarith only [h,a]
  rw [b,Real.log_lt_log_iff (by positivity) (by positivity)]
  norm_cast

theorem fits_iff (p : 0 < x) (j : ℕ) (w : Rate := original) :
    Fits x j w ↔ cutoff^w.num * 2^(w.den*j) < x^w.num := by
  have q : 0 < cutoff := by unfold cutoff; positivity
  have b : log ((cutoff:ℝ)^w.num * 2^(w.den*j)) < log ((x:ℝ)^w.num) ↔ Fits x j w := by
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,Fits]
    push_cast
    rw [add_comm]
  rw [← b,Real.log_lt_log_iff (by positivity) (by positivity)]
  norm_cast

theorem above_cutoff (p : 0 < x) (h : Fits x j w) : cutoff < x := by
  apply (Nat.pow_lt_pow_iff_left w.pos.ne').mp
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    ((fits_iff p j w).mp h)

theorem log_length (p : 0 < x) (b : x < 2^n) : log x < n * log 2 := by
  have l := log_lt_log (by positivity : (0:ℝ) < x)
    (show (x:ℝ) < 2^n by exact_mod_cast b)
  rwa [log_pow] at l

theorem fits_budget (p : 0 < x) (b : x < 2^n) (h : Fits x j w) : w.den*j < w.num*n := by
  have q : 0 < cutoff := Nat.two_pow_pos _
  have l : 2^(w.den*j) < (2^n)^w.num :=
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos q)).trans_lt
      (((fits_iff p j w).mp h).trans (Nat.pow_lt_pow_left b w.pos.ne'))
  rw [← pow_mul,Nat.mul_comm n] at l
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp l

theorem fits_length (p : 0 < x) (b : x < 2^n) (h : Fits x j w) : j < 2*n := by
  have l := (fits_budget p b h).trans_le (Nat.mul_le_mul_right n w.upper)
  rw [Nat.mul_comm 2 w.den,Nat.mul_assoc] at l
  exact Nat.lt_of_mul_lt_mul_left l

theorem pass_iff (p : 0 < x) (b : x < 2^n) (w : Rate := original) :
    Pass x w ↔ x % 2 = 0 ∨ ∃ j < 2*n,
      (3:ℕ)^(100000*oddSteps (j+1) x) < 2^(99999*(j+1)) ∧
      cutoff^w.num * 2^(w.den*j) < x^w.num := by
  refine or_congr Iff.rfl ⟨?_,?_⟩
  · rintro ⟨j,a,h⟩
    exact ⟨j,fits_length p b h,(tilt_pos_iff _ _).mp a,(fits_iff p _ w).mp h⟩
  rintro ⟨j,_,a,h⟩
  exact ⟨j,(tilt_pos_iff _ _).mpr a,(fits_iff p _ w).mpr h⟩

theorem pass_even (e : x % 2 = 0) : 0 < tilt x 1 := by
  simp only [tilt,gap,oddSteps,ite_eq_left e,Nat.cast_one]
  linarith only [log_two_pos]

theorem lower (p : 0 < x) (t : ℕ) :
    log x ≤ log (orbit shortcut t x) + tilt x t + t * log 2 / 100000 := by
  have e := error_nonneg p t
  rw [error_gap] at e
  unfold tilt
  linarith only [e]

theorem pass_error (p : 0 < x) (a : Pass x w) :
    errorTerm 1 x ≤ log 2 / 200000 := by
  rcases a with e | ⟨j,_,h⟩
  · have u : (0:ℝ) < shortcut x := by
      exact_mod_cast (show 0 < shortcut x from shortcut_positive p 1)
    have w : (2:ℝ) * shortcut x = x := by
      exact_mod_cast (show 2*shortcut x = x by rw [shortcut,ite_eq_left e]; omega)
    have v := congrArg log w
    rw [log_mul (by positivity) u.ne'] at v
    rw [error_gap,show orbit shortcut 1 x = shortcut x by rfl,gap]
    simp only [oddSteps,ite_eq_left e,Nat.cast_one]
    linarith only [v,log_two_pos]
  have q : (2:ℝ)^20 ≤ x := by exact_mod_cast (above_cutoff p h).le
  apply (LeadTrit.single_error p).1.trans
  apply (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 3*2^20)
    (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 3))).trans
  linarith only [log_floor]

theorem upper (p : 0 < x) (h : ∀ i < t, Pass (orbit shortcut i x) w) :
    log (orbit shortcut t x) + tilt x t + t * log 2 / 200000 ≤ log x := by
  have w : errorTerm t x ≤ t * log 2 / 200000 := by
    induction t with
    | zero => simp [error_gap,gap,orbit,oddSteps]
    | succ t ih =>
      rw [error_step t 1,Nat.cast_succ]
      linarith only [ih (fun i a => h i (by omega)),
        pass_error (shortcut_positive p t) (h t (by omega))]
  rw [error_gap] at w
  unfold tilt
  linarith only [w]

end
end ConjectureLab.Collatz.Carrier
