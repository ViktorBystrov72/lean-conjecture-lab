module

public import ConjectureLab.CollatzQueryEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A subpower loss in the range of uniformity

The order can grow with k. The polynomial sparse range is an immediate
consequence of the explicit triangular threshold.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

variable {k m d q y L : ℕ}

theorem sparse (p : 0 < d) (u : ¬3 ∣ y) (s : 400*d ≤ k)
    (b : 32*3^m*d ≤ k) (t : k ≤ 3^(m.choose 2)) :
    |relative k d y - 1| ≤ 408*d/k := by
  have a : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have c : (400:ℝ)*d ≤ k := by exact_mod_cast s
  have e : (32:ℝ)*3^m*d ≤ k := by exact_mod_cast b
  have h : Ratio k d (2*d/k) := by
    refine ⟨by omega,by positivity,?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ a]
    nlinarith only [mul_le_mul_of_nonneg_left
      (show 2*(d:ℝ) ≤ k by exact_mod_cast (show 2*d ≤ k by omega)) (Nat.cast_nonneg d),
      (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have l : (200:ℝ)*(2*d/k) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ a]; linarith
  have w : (16:ℝ)*3^m*(2*d/k) ≤ 1 := by rw [← mul_div_assoc,div_le_iff₀ a]; linarith
  exact (uniform h l w t p u).trans_eq (by ring)

theorem order_exists (k : ℕ) : ∃ m : ℕ, k ≤ 3^(m.choose 2) := by
  refine ⟨k+2,(Nat.lt_pow_self (n := k) (show 1 < 3 by decide)).le.trans ?_⟩
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide),show k+2-1=k+1 by omega]
  nlinarith

theorem order_large (h : 3^((2*q+6).choose 2) < k) :
    ∃ m : ℕ, k ≤ 3^(m.choose 2) ∧ 400 ≤ 32*3^m ∧ (32*3^m)^q ≤ k := by
  let m := Nat.find (order_exists k)
  have t : k ≤ 3^(m.choose 2) := Nat.find_spec (order_exists k)
  have l : 2*q+6 < m := by
    by_contra! e
    exact h.not_ge (t.trans (Nat.pow_le_pow_right (by decide) (Nat.choose_le_choose 2 e)))
  have a : 3^((m-1).choose 2) < k :=
    Nat.lt_of_not_ge (Nat.find_min (order_exists k) (show m-1 < m by omega))
  have e : (m+4)*q ≤ (m-1).choose 2 := by
    rw [Nat.choose_two_right,Nat.le_div_iff_mul_le (by decide)]
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (show 2*q+7 ≤ m by omega)
    rw [hb,show 2*q+7+b-1=2*q+6+b by omega,show 2*q+6+b-1=2*q+5+b by omega]
    nlinarith
  refine ⟨m,t,?_,?_⟩
  · have := Nat.pow_le_pow_right (show 0<3 by decide) (show 3 ≤ m by omega)
    omega
  calc
    _ ≤ (3^(m+4))^q := by
      rw [pow_add,mul_comm (3^m)]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by decide)) _
    _ = 3^((m+4)*q) := (pow_mul _ _ _).symm
    _ ≤ _ := (Nat.pow_le_pow_right (by decide) e).trans a.le

theorem scale_le (a : L^q ≤ k) (b : d^q ≤ k^(q-1)) (v : 0 < q) : L*d ≤ k := by
  rw [← Nat.pow_le_pow_iff_left v.ne',mul_pow]
  exact (Nat.mul_le_mul a b).trans_eq (by
    rw [← pow_succ',Nat.sub_add_cancel v])

theorem power_error (p : 0 < d) (u : ¬3 ∣ y) (v : 0 < q)
    (h : 3^((2*q+6).choose 2) < k) (b : d^q ≤ k^(q-1)) :
    |relative k d y - 1| ≤ 408*d/k := by
  obtain ⟨m,t,l,a⟩ := order_large h
  have w := scale_le a b v
  exact sparse p u ((Nat.mul_le_mul_right d l).trans w) w t

end
end ConjectureLab.Collatz.Census
