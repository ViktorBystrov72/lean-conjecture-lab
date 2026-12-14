module

public import ConjectureLab.CollatzCoalescenceLeast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Comparing the error with the leading binomial coefficient
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

open Census

noncomputable section

variable {k d y q : ℕ}

/-- A convenient quantitative description of the sparse range. -/
structure Range (k d q : ℕ) : Prop where
  pos : 0 < d
  order : 0 < q
  time : 3^((2*q+6).choose 2) < k
  weight : d^q ≤ k^(q-1)

theorem Range.small (r : Range k d q) : 408*d ≤ k := by
  obtain ⟨m,t,_,b⟩ := order_large r.time
  have u := scale_le b r.weight r.order
  have v : 3 ≤ m := by
    by_contra! l
    have a := r.time.trans_le t
    exact a.not_ge (Nat.pow_le_pow_right (by decide) (Nat.choose_le_choose 2 (by omega)))
  exact (Nat.mul_le_mul_right d ((by decide : 408 ≤ 32*3^3).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) v)))).trans u

theorem Range.time_pos (r : Range k d q) : (0:ℝ) < k :=
  by exact_mod_cast Nat.zero_lt_of_lt r.time

theorem Range.choose_pos (r : Range k d q) : (0:ℝ) < k.choose d := by
  have := r.small
  exact_mod_cast Nat.choose_pos (by omega : d ≤ k)

theorem Range.ratio (r : Range k d q) : Ratio k d (2*d/k) := by
  have p := r.time_pos
  have s := r.small
  refine ⟨by omega,by positivity,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  nlinarith only [mul_le_mul_of_nonneg_left
    (show 2*(d:ℝ) ≤ k by exact_mod_cast (show 2*d ≤ k by omega)) (Nat.cast_nonneg d),
    (Nat.cast_nonneg d : (0:ℝ) ≤ d)]

theorem Range.upper (r : Range k d q) (u : ¬3 ∣ y) :
    2*3^(d-1)*(size k d y:ℝ) ≤ 2*k.choose d := by
  have b := power_error r.pos u r.order r.time r.weight
  have a : 408*(d:ℝ)/k ≤ 1 := (div_le_one r.time_pos).mpr (by exact_mod_cast r.small)
  exact (div_le_iff₀ r.choose_pos).mp
    (show relative k d y ≤ 2 by linarith only [(abs_le.mp (b.trans a)).2])

theorem Range.prev_upper (r : Range k d q) (u : ¬3 ∣ y) :
    2*3^(d-1)*(size k (d-1) y:ℝ) ≤ 12*d/k*k.choose d := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero r.pos.ne'
  rw [Nat.succ_sub_one]
  have a : 2*3^d*(size k d y:ℝ) ≤ 6*k.choose d := by
    by_cases l : d = 0
    · simp [l,zero_odd]; norm_num
    have b : Range k d q := ⟨Nat.pos_of_ne_zero l,r.order,r.time,
      (Nat.pow_le_pow_left (Nat.le_succ d) q).trans r.weight⟩
    have e := mul_le_mul_of_nonneg_left (b.upper u) (by norm_num : (0:ℝ) ≤ 3)
    rw [show 3*(2*3^(d-1)*(size k d y:ℝ)) = 2*(3^(d-1)*3)*size k d y by ring,
      ← pow_succ,Nat.sub_add_cancel b.pos] at e
    linarith only [e]
  exact a.trans ((mul_le_mul_of_nonneg_left r.ratio.prev
    (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by ring))

end

end ConjectureLab.Collatz.Coalescence
