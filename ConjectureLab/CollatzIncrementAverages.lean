module

public import ConjectureLab.CollatzIncrementTriples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging by the last ternary digit of the target
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass SlopeLaw

theorem sum_triples (l : 0 < d) (f : ℕ → ℝ) :
    ∑ z ∈ units d, triple d z f = ∑ w ∈ units (d+1), f w := by
  unfold triple
  rw [← sum_product']
  apply sum_bij (fun p _ => 3^d*p.2+p.1)
  · rintro ⟨z,i⟩ h
    obtain ⟨a,b⟩ := mem_product.mp h
    have c : z < 3^d := mem_range.mp (mem_filter.mp a).1
    have e : i < 3 := mem_range.mp b
    have u : ¬3 ∣ z := (mem_filter.mp a).2
    have m : 3 ∣ 3^d*i := dvd_mul_of_dvd_left (dvd_pow_self _ l.ne') _
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · change 3^d*i+z < _
      rw [pow_succ]
      have q := Nat.mul_le_mul_left (3^d) e
      rw [Nat.mul_succ] at q
      omega
    change ¬3 ∣ 3^d*i+z
    omega
  · rintro ⟨z,i⟩ a ⟨w,j⟩ b h
    have c : z < 3^d := mem_range.mp (mem_filter.mp (mem_product.mp a).1).1
    have e : w < 3^d := mem_range.mp (mem_filter.mp (mem_product.mp b).1).1
    change 3^d*i+z = 3^d*j+w at h
    have f := congrArg (· % 3^d) h
    simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt e] at f
    subst w
    have r := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^d) (Nat.add_right_cancel h)
    subst j
    rfl
  · intro w h
    have b := mem_range.mp (mem_filter.mp h).1
    rw [pow_succ,mul_comm] at b
    refine ⟨⟨w%3^d,w/3^d⟩,mem_product.mpr ⟨unit_residue l (mem_filter.mp h).2,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr b)⟩,Nat.div_add_mod _ _⟩
  exact fun _ _ => rfl

theorem sum_weights (d : ℕ) :
    ∑ z ∈ units d, weight d z = 3^d * density d := by
  rw [density,mul_sum]
  refine sum_congr rfl fun z h => ?_
  rw [weight,gain,time,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp h).1),← mul_div_assoc,
    mul_one]

theorem sum_diff (l : 0 < d) :
    ∑ w ∈ units (d+1), diff d w = ∑ w ∈ units (d+1), correction (d+1) w -
      3 * ∑ z ∈ units d, correction d z := by
  simp only [diff,sum_sub_distrib]
  rw [← sum_triples l (correction d)]
  simp [triple,correction_shift,mul_sum]

theorem density_lower (l : 0 < d) : 3 * density d / 4 < density (d+1) := by
  have h : (units d).Nonempty := ⟨_, unit_residue l (z:=1) (by decide)⟩
  have a := sum_lt_sum_of_nonempty h (fun z u => growth l (mem_filter.mp u).2)
  rw [← sum_div,← mul_sum,sum_weights,sum_triples l,sum_weights,pow_succ] at a
  apply (mul_lt_mul_iff_right₀ (by positivity : (0:ℝ)<3^d)).mp
  linarith only [a]

end
end ConjectureLab.Collatz.Increments
