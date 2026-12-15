module

public import ConjectureLab.CollatzTiltActivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bound on the duration of common-parity stretches
-/

@[expose] public section
namespace ConjectureLab.Collatz.Tilt

open Finset Partners Real Synchronization
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H L W : ℕ}

theorem bits_log (g : ℕ) : Fusion.bits g ≤ Nat.log 2 g := by
  rcases Nat.eq_zero_or_pos g with b|b
  · simp [b,Fusion.bits]
  apply (Nat.le_log_iff_pow_le (by decide) b.ne').mpr
  exact Nat.le_of_dvd b ((Nat.prime_two.pow_dvd_iff_le_factorization b.ne').mpr le_rfl)

theorem fund_bound (Q : Node) : funds Q ≤ (Nat.log 2 Q.gap:ℝ)+2 := by
  unfold funds
  have h := credit_le Q
  have := bits_log Q.gap
  unfold Fusion.delay at h
  split
  · positivity
  exact_mod_cast (show credit Q ≤ Nat.log 2 Q.gap+2 by split at h <;> omega)

def held (P : Duo) := weight P.see.gap * funds P.see
def rent (P : Duo) := cost P.see

theorem held_nonneg (P : Duo) : 0 ≤ held P :=
  mul_nonneg (weight_pos _).le (funds_nonneg _)

theorem held_bound (P : Duo) : held P ≤ 200 * gauge P := by
  let g := P.see.gap
  have h : funds P.see ≤ 200*(1+1/198)^g := by
    have v : (Nat.log 2 g:ℝ) ≤ g := by exact_mod_cast Nat.log_le_self 2 g
    have w := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/198) g
    have u : funds P.see ≤ (Nat.log 2 g:ℝ)+2 := fund_bound _
    linarith only [v,w,u]
  have a := mul_le_mul_of_nonneg_left h (weight_pos g).le
  rw [mul_left_comm (weight g),weight,← mul_pow,show (99/100:ℝ)*(1+1/198)=199/200 by norm_num] at a
  exact a

theorem held_le (P : Duo) : held P ≤ 200 :=
  (held_bound _).trans (by linarith only [gauge_le P])

variable (θ : Bias) (P : Duo)

theorem mix_drop {x y z : ℝ} (a : x ≤ z) (b : y ≤ z) (c : x+y+1 ≤ 2*z) :
    mix θ P.ref x y + 1/4 ≤ z := by
  have e := mul_le_mul_of_nonneg_right (vote_bounds θ P.ref 0).1 (sub_nonneg.mpr a)
  have f := mul_le_mul_of_nonneg_right (vote_bounds θ P.ref 1).1 (sub_nonneg.mpr b)
  unfold mix
  linarith only [e,f,c,congrArg (· * z) (vote_sum θ P.ref)]

theorem funds_drop (h : ¬P.see.mixed) (g : 0 < P.see.gap) :
    mix θ P.ref (funds (P.next 0).see) (funds (P.next 1).see) + 1/4 ≤ funds P.see := by
  rw [funds_sym.next,funds_sym.next]
  simp only [funds,(same_gap h).1,(same_gap h).2,ite_eq_right g.ne']
  apply mix_drop
  · exact_mod_cast (wait_le h g 0 (by decide)).1
  · exact_mod_cast (wait_le h g 1 le_rfl).1
  exact_mod_cast wait_drop h g

theorem gauge_child (i : ℕ) : gauge (P.next i) ≤ 2*gauge P := by
  have e : P.see.gap ≤ (P.next i).see.gap+1 := by
    have := parity_le P.row i
    have := parity_le P.ref i
    rw [gap_value,gap_value,Duo.next,Duo.follow,branch_step,branch_step]
    simp only
    omega
  have a := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 199/200) (by norm_num) e
  rw [pow_succ] at a
  unfold gauge decay
  linarith only [a,show 0 < (199/200:ℝ)^P.see.gap by positivity]

end
end ConjectureLab.Collatz.Tilt
