module

public import ConjectureLab.CollatzLinearRouteScales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering a frequency from the lower endpoint and the carries
-/

@[expose] public section
namespace ConjectureLab.Collatz.LinearRoute

open Finset Route Real
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t l d r : ℕ} {a : Bool} {w v u : List Bool}
variable {e f : List ℤ} {z : ℝ}
def bottom (n x : ℕ) (w : List Bool) :=
  location (n-w.length) (ancestor n x w)

theorem bottom_cons (n x : ℕ) (w : List Bool) (a : Bool) :
    bottom n x (a::w) = bottom (n-1) (parent n x a) w := by
  rw [bottom,bottom,ancestor,List.length_cons,show n-(w.length+1)=n-1-w.length by omega]

theorem difference (l : w.length ≤ n) (k : w.length ≤ m)
    (e : digits n x w = digits m y w) :
    2^width w * (bottom n x w-bottom m y w) =
      27^w.length * (location n x-location m y) := by
  induction w generalizing n m x y with
  | nil => simp [bottom,width,ancestor]
  | cons a w ih =>
    simp only [List.length_cons] at l k
    simp only [digits,List.cons.injEq] at e
    rw [bottom_cons,bottom_cons,width,pow_add,mul_assoc,ih (by omega) (by omega) e.2,
      mul_left_comm,mul_sub,location_step (by omega),location_step (by omega),e.1,
      List.length_cons,pow_succ]
    ring

theorem unique (l : w.length ≤ n) (a : x < 27^n) (b : y < 27^n)
    (f : digits n x w = digits n y w) (e : ancestor n x w = ancestor n y w) : x=y := by
  have g := difference l l f
  simp only [bottom,e,sub_self,mul_zero] at g
  have d := sub_eq_zero.mp (mul_left_cancel₀ (by positivity : (27:ℝ)^w.length ≠ 0)
    (g.symm.trans (mul_zero _).symm))
  apply rep_inj a b
  exact_mod_cast (div_left_inj₀ (by positivity : (27:ℝ)^n ≠ 0)).mp d

theorem tight (l : w.length ≤ n) (k : w.length ≤ m)
    (e : digits n x w = digits m y w) :
    2^(157*w.length)*|bottom n x w-bottom m y w| ≤ 1 := by
  obtain ⟨p,q⟩ := location_range n x
  obtain ⟨s,t⟩ := location_range m y
  have r : |location n x-location m y| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have d := congrArg abs (difference l k e)
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^width w),abs_mul,
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 27^w.length)] at d
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^(5*w.length))
  rw [← mul_assoc,← pow_add,mul_one]
  have g := (width_bounds w).1
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (by omega : 5*w.length+157*w.length ≤ width w)) (abs_nonneg _))
  rw [d,pow_mul]
  exact (mul_le_of_le_one_right (by positivity) r).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _)

theorem scaled (l : w.length ≤ n) (e : digits n x w = List.replicate w.length 0) :
    27^w.length*location n x = 2^width w*bottom n x w := by
  have u := (zero_run l (zeros_dvd e)).2
  have v : 2^width w*(rep (n-w.length) (ancestor n x w):ℝ) = rep n x := by
    exact_mod_cast u
  unfold bottom location
  rw [← mul_div_assoc,← mul_div_assoc,v]
  have p : (27:ℝ)^n = 27^w.length*27^(n-w.length) := by rw [← pow_add,Nat.add_sub_of_le l]
  rw [p]
  field_simp

end
end ConjectureLab.Collatz.LinearRoute
