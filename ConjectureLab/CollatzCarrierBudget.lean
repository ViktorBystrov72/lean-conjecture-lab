module

public import ConjectureLab.CollatzCarrierDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform bound at every tilted record

At a record all backwards suffix multipliers decrease geometrically.
We absorb all affine offsets into a single constant.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Carrier

open Finset Real Periods Peaks InverseMass
noncomputable section

variable {x t i j n : ℕ} {rate : Rate}

theorem Record.tail (a : Record x (i+j)) : Record (orbit shortcut i x) j := by
  intro k h
  have b := a (i+k) (Nat.add_le_add_left h i)
  rw [tilt_add,tilt_add x i j] at b
  exact le_of_add_le_add_left b

theorem Record.nonneg (a : Record x t) : 0 ≤ tilt x t := by
  simpa only [tilt_zero] using a 0 (Nat.zero_le t)

theorem Record.strict (a : Record x t) (h : i < t) : tilt x i < tilt x t := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h.le
  refine lt_of_le_of_ne (a i h.le) ?_
  rw [tilt_add]
  exact fun b => tilt_ne _ (by omega : 0 < j) (by linarith only [b])

def decay (t : ℕ) : ℝ := exp (-(t * log 2 / 100000))

theorem Record.slope_le (a : Record x t) : slope t x ≤ decay t := by
  rw [decay,← log_le_iff_le_exp (slope_pos _ _),Peaks.slope,gain,
    log_div (by positivity) (by positivity),log_pow,log_pow]
  have h := a.nonneg
  unfold tilt gap at h
  linarith only [h]

theorem decay_step (t : ℕ) :
    decay (t+1)/3 ≤ 100000 * (decay t - decay (t+1)) := by
  have h : decay t = decay (t+1) * exp (log 2 / 100000) := by
    rw [decay,decay,← exp_add,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  have l : 1 + 1/300000 ≤ exp (log 2 / 100000) := by
    linarith only [log_floor,add_one_le_exp (log 2 / 100000)]
  have q : 0 < decay (t+1) := exp_pos _
  linarith only [h,mul_le_mul_of_nonneg_left l q.le]

private theorem first_step (x : ℕ) :
    (shortcut x:ℝ) ≤ slope 1 x * ((x:ℝ)+1/3) := by
  by_cases e : x%2 = 0
  · have w : (2:ℝ)*shortcut x=x := by
      exact_mod_cast (show 2*shortcut x=x by rw [shortcut,ite_eq_left e]; omega)
    simp only [Peaks.slope,gain,oddSteps,ite_eq_left e,pow_one]
    norm_num
    linarith only [w]
  have w : (2:ℝ)*shortcut x=3*x+1 := by
    exact_mod_cast (show 2*shortcut x=3*x+1 by rw [shortcut,ite_eq_right e]; omega)
  simp only [Peaks.slope,gain,oddSteps,ite_eq_right e,pow_one]
  norm_num
  linarith only [w]

theorem Record.offset (a : Record x t) :
    (orbit shortcut t x:ℝ) ≤ slope t x * x + 100000 * (1 - decay t) := by
  induction t generalizing x with
  | zero => simp [orbit,decay]
  | succ t ih =>
    have s : slope (t+1) x = slope 1 x * slope t (shortcut x) := by
      rw [add_comm t 1,slope_add]; rfl
    have b : Record (shortcut x) t := by
      rw [add_comm t 1] at a
      exact a.tail (i:=1)
    have l := mul_le_mul_of_nonneg_left (first_step x) (slope_pos t (shortcut x)).le
    have m := a.slope_le
    rw [s] at m
    rw [orbit,s]
    linarith only [ih b,l,m,decay_step t]

theorem Record.small (a : Record x t) (b : x < 2^n) (l : 100000*n ≤ t) :
    orbit shortcut t x < cutoff := by
  have h : decay t * 2^n ≤ 1 := by
    have f := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr l) log_two_pos.le
    push_cast at f
    have r : (2:ℝ)^n = exp (n * log 2) := by
      rw [exp_nat_mul,exp_log (by norm_num)]
    rw [decay,r,← exp_add,exp_le_one_iff]
    linarith only [f]
  have q : 0 < decay t := exp_pos _
  have u : (orbit shortcut t x:ℝ) < 2^20 := by
    have k := mul_le_mul_of_nonneg_right a.slope_le (Nat.cast_nonneg (α := ℝ) x)
    have r := mul_lt_mul_of_pos_left (show (x:ℝ) < 2^n by exact_mod_cast b) q
    linarith only [a.offset,k,r,h,q]
  unfold cutoff
  exact_mod_cast u

theorem Record.drops (a : Record x t) (p : 0 < x)
    (h : ∀ i < t, Pass (orbit shortcut i x) rate) (l : 0 < t) : orbit shortcut t x < x := by
  have u := shortcut_positive p t
  have m : log (orbit shortcut t x) < log x := by
    linarith only [upper p h,a.nonneg,
      mul_pos (show (0:ℝ) < t by exact_mod_cast l) log_two_pos]
  exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp m

theorem Record.floor (a : Record x t) (p : 0 < x)
    (h : ∀ i < t, Pass (orbit shortcut i x) rate) (b : i < t) :
    orbit shortcut t x < orbit shortcut i x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b.le
  rw [shortcut_orbit_add]
  apply a.tail.drops (rate := rate) (shortcut_positive p i) _ (by omega)
  intro k hk
  rw [← shortcut_orbit_add]
  exact h _ (by omega)

end
end ConjectureLab.Collatz.Carrier
