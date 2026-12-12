module

public import ConjectureLab.LogTwoThreeDenominators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Choose.Factorization

/-!
# Chebyshev's factorial ratio for common denominators

Multiplying a denominator for 1 through 5t by
(30t)! t! / ((15t)! (10t)! (6t)!) covers 1 through 30t.
The proof compares Legendre sums one prime power at a time.
-/

@[expose] public section
namespace ConjectureLab
namespace LogTwoThree
open Finset

/-- Numerator in Chebyshev's ratio. -/
def top (t : ℕ) := (30*t).factorial * t.factorial

/-- Denominator in Chebyshev's ratio. -/
def bottom (t : ℕ) := (15*t).factorial * (10*t).factorial * (6*t).factorial

private theorem quotient_shift (n d s : ℕ) (hs : 0 < s) :
    s*n / d / s = n/d := by
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm d s, Nat.mul_div_mul_left _ _ hs]

private theorem floor_terms {k D t : ℕ} (h : Clears D (5*t)) (hp : 0 < k) (hk : k ≤ 30*t)
    (d : ℕ) (hd : 0 < d) :
    (if d ∣ k then 1 else 0) + (15*t/d + 10*t/d + 6*t/d) ≤
      (if d ∣ D then 1 else 0) + (30*t/d + t/d) := by
  have two : 30*t/d/2 = 15*t/d := by
    rw [show 30*t = 2*(15*t) by omega,quotient_shift _ _ _ (by decide)]
  have three : 30*t/d/3 = 10*t/d := by
    rw [show 30*t = 3*(10*t) by omega,quotient_shift _ _ _ (by decide)]
  have five : 30*t/d/5 = 6*t/d := by
    rw [show 30*t = 5*(6*t) by omega,quotient_shift _ _ _ (by decide)]
  have all := quotient_shift t d 30 (by decide)
  have weak : 15*t/d + 10*t/d + 6*t/d ≤ 30*t/d + t/d := by omega
  split
  · rename_i mem
    by_cases small : d ≤ 5*t
    · rw [ite_eq_left (h d hd small)]
      omega
    have lo : 1 ≤ 30*t/d := (Nat.le_div_iff_mul_le hd).mpr (by
      rw [one_mul]
      exact (Nat.le_of_dvd hp mem).trans hk)
    have hi : 30*t/d < 6 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
    omega
  omega

private theorem factor_cover {k D t : ℕ} (h : Clears D (5*t)) (dp : 0 < D)
    (hp : 0 < k) (hk : k ≤ 30*t) (p : ℕ) (prime : p.Prime) :
    (k*bottom t).factorization p ≤ (D*top t).factorization p := by
  let b := Nat.log p (30*t+D)+1
  have lt (n : ℕ) (hn : n ≤ 30*t+D) : Nat.log p n < b :=
    Nat.lt_succ_of_le (Nat.log_mono_right hn)
  have kp := Nat.lt_pow_of_log_lt prime.one_lt (lt k (by omega))
  have large := Nat.lt_pow_of_log_lt prime.one_lt (lt D (by omega))
  unfold top bottom
  rw [Nat.factorization_mul hp.ne' (by positivity), Nat.factorization_mul dp.ne' (by positivity),
    Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [Nat.factorization_eq_card_pow_dvd_of_lt prime hp kp,
    Nat.factorization_eq_card_pow_dvd_of_lt prime dp large,
    Nat.factorization_factorial prime (lt (15*t) (by omega)),
    Nat.factorization_factorial prime (lt (10*t) (by omega)),
    Nat.factorization_factorial prime (lt (6*t) (by omega)),
    Nat.factorization_factorial prime (lt (30*t) (by omega)),
    Nat.factorization_factorial prime (lt t (by omega))]
  simp only [card_filter, ← sum_add_distrib]
  exact sum_le_sum fun i _ => floor_terms h hp hk _ (pow_pos prime.pos i)

theorem factorial_cover {k D t : ℕ} (h : Clears D (5*t)) (dp : 0 < D)
    (hp : 0 < k) (hk : k ≤ 30*t) : k*bottom t ∣ D*top t := by
  apply (Nat.factorization_le_iff_dvd (by unfold bottom; positivity)
    (by unfold top; positivity)).mp
  intro p
  by_cases prime : p.Prime
  · exact factor_cover h dp hp hk p prime
  rw [Nat.factorization_eq_zero_of_not_prime _ prime]
  exact Nat.zero_le _


/-- The denominator for the smaller interval can absorb the full
denominator of the ratio. No division with a remainder is needed. -/
theorem clear_factorials {t D : ℕ} (h : Clears D (5*t)) (dp : 0 < D) :
    ∃ E : ℕ, 0 < E ∧ E * bottom t = D * top t ∧ Clears E (30*t) := by
  by_cases zero : t = 0
  · subst t
    refine ⟨D,dp,by simp [top,bottom],?_⟩
    intro k kp hk
    omega
  have dvd := factorial_cover (k := 1) h dp (by decide) (by omega)
  rw [one_mul] at dvd
  obtain ⟨E, eq⟩ := dvd
  have bp : 0 < bottom t := by unfold bottom; positivity
  have pos : 0 < bottom t * E := by rw [← eq]; unfold top; positivity
  refine ⟨E,Nat.pos_of_mul_pos_left pos,by rw [eq,mul_comm],?_⟩
  intro k kp hk
  have dk := factorial_cover h dp kp hk
  rw [eq,mul_comm k] at dk
  exact (mul_dvd_mul_iff_left bp.ne').mp dk

end LogTwoThree
end ConjectureLab
