module

public import ConjectureLab.CollatzIncrementLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A strict positive increment in every component
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


def Rising (n : ℕ) : Prop := 3*least n < least (grow n)

theorem rise_exists (pn : 0 < n) : ∃ i, Rising (orbit grow i n) := by
  by_contra! f
  have bound (i : ℕ) : least (orbit grow i n) ≤ (3:ℝ)^i*n := by
    induction i with
    | zero => simpa [orbit] using least_self pn
    | succ i ih =>
      rw [grow_add,pow_succ',mul_assoc]
      exact (le_of_not_gt (f i)).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  obtain ⟨i,a⟩ := (above_start pn).exists
  obtain ⟨d,h⟩ := (settled (positive pn i)).exists
  exact (bound i).not_gt ((a d).trans_eq h)

theorem rising_scale (pn : 0 < n) (k : ℕ) : Rising (2^k*n) ↔ Rising n := by
  have e : grow (2^k*n) = 2^k*grow n := grow_scale 1 _ _
  have p : 0 < grow n := positive pn 1
  rw [Rising,Rising,e,least_scale pn,least_scale p,mul_left_comm]
  exact mul_lt_mul_iff_right₀ (by positivity)

theorem rising_same (pn : 0 < n) (a : Same n m) : Rising n ↔ Rising m := by
  have b : Same (grow n) (grow m) := a.iterate 1
  rw [Rising,Rising,least_same pn a,least_same (show 0 < grow n from positive pn 1) b]

theorem rising_odd (pn : 0 < n) (r : Rising n) :
    ∃ k l x, Same (2^k*n) (2^l*x) ∧ ¬2 ∣ x ∧ Bottom x ∧ Rising x := by
  obtain ⟨k,y,p,s,b⟩ := floor_exists pn
  obtain ⟨i,x,o,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd p.ne' 2 (by decide)
  exact ⟨k,i,x,s,o,(bottom_scale i x).mp b,(rising_scale (by omega : 0 < x) i).mp
    ((rising_same (by positivity) s).mp ((rising_scale pn k).mpr r))⟩

theorem witness (pn : 0 < n) (m : ¬ReachesOne step n) :
    ∃ x, 1 < x ∧ ¬2 ∣ x ∧ Bottom x ∧ Rising x ∧ ¬ReachesOne step x := by
  obtain ⟨i,r⟩ := rise_exists pn
  obtain ⟨k,l,x,s,o,b,a⟩ := rising_odd (positive pn i) r
  have f : ¬ReachesOne step (2^k*orbit grow i n) := by
    intro h
    exact advance_miss pn m i (reachesOne_of_shortcut_meeting
      (show orbit shortcut 0 (orbit grow i n) = orbit shortcut k (2^k*orbit grow i n) from
        (halves k _).1.symm) h)
  have g := scale_miss (partner_miss (j := 0)
    (Nat.mul_pos (Nat.two_pow_pos _) (positive pn i)) f s)
  have ne : x ≠ 1 := fun e => g ⟨0,by rw [e]; rfl⟩
  exact ⟨_,by omega,o,b,a,g⟩

end
end ConjectureLab.Collatz.Increments
