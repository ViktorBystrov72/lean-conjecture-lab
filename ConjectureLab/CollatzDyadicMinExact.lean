module

public import ConjectureLab.CollatzDyadicMinPeriod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# When does a given binary denominator attain the optimum?
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem clock_solution (h : 0 < d) (u : ¬3 ∣ z) (o : ¬2 ∣ z) :
    ∃ x, Optimal d (clock d (z%3^d)) x z := by
  obtain ⟨t,x,a⟩ := exists_odd u o d
  rw [clock_eq h a]
  exact ⟨x,a⟩

theorem left_optimal (pn : 0 < n) (r : Read d n t z) (a : Optimal d s x z) (k : ℕ) :
    2^s * left d (2^k*n) = 2^(k+t)*x ↔ s ≤ k+t := by
  have e : orbit grow d (2^k*n) = 2^(k+t)*z := by
    rw [grow_scale,r.1,pow_add,mul_assoc]
  refine ⟨fun q => ?_,fun l => ?_⟩
  · have b : Read 0 (2^s * left d (2^k*n)) (k+t) x := ⟨q,a.odd⟩
    exact b.div_iff.mp (dvd_mul_right _ _)
  have b : orbit grow d (2^(k+t-s)*x) = orbit grow d (2^k*n) := by
    rw [e,grow_scale,image_of_path a.path,← mul_assoc,Nat.pow_sub_mul_pow 2 l]
  refine le_antisymm ?_ (a.least (path_to_odd (left_pos (by positivity) _)
    ((left_image _ _).trans e) r.2))
  have c := Nat.mul_le_mul_left (2^s) (left_le b)
  rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le l] at c

def Exact (d n k : ℕ) : Prop := 2^(3*d)*left d (2^k*n) = 2^k*low d n

theorem denominator (h : 0 < d) (pn : 0 < n) (r : Read d n t z) :
    Exact d n k ↔ clock d (z%3^d) ≤ k+t := by
  obtain ⟨x,a⟩ := clock_solution h (r.unit pn h) r.2
  have l := (a.time r.2).2
  have b := r.div_iff.mp (time_divides pn d)
  have e := (left_optimal pn r a (3*d)).mpr (by omega)
  rw [← left_optimal pn r a k,Exact,low]
  have u := Nat.two_pow_pos (clock d (z%3^d))
  rw [← mul_right_inj' u.ne',mul_left_comm,mul_left_comm _ (2^k),e,
    ← mul_assoc (2^k),← pow_add,add_left_comm, pow_add 2 (3*d),mul_assoc]
  exact mul_right_inj' (Nat.two_pow_pos _).ne'

end
end ConjectureLab.Collatz.DyadicMin
