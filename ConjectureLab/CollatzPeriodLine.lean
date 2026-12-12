module

public import ConjectureLab.CollatzOrdinaryPeriods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.LogTwoThree

/-!
# The lattice of cycle clocks in a thin strip

For w = a p + b u, a short interval in w and a small log gap force
collinearity of the possible lattice points (p,u). A short horizontal
increment then forces vertical separation for every pair of readings.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods

private theorem lower2 : (1:ℝ)/2 ≤ Real.log 2 := by
  have aux := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at aux
  linarith

private theorem lower3 : (1:ℝ)/2 ≤ Real.log 3 :=
  lower2.trans (Real.log_le_log (by norm_num) (by norm_num))

private theorem shift_bound {p u q v : ℕ} (lt : p < q) (h : v ≤ u) :
    1/2 ≤ gap q v - gap p u := by
  have a : 1 + (p:ℝ) ≤ q := by exact_mod_cast (show 1+p ≤ q by omega)
  have b : (v:ℝ) ≤ u := by exact_mod_cast h
  have lp : 0 < Real.log 2 := by linarith [lower2]
  have lq : 0 < Real.log 3 := by linarith [lower3]
  unfold gap
  linarith only [lower2, mul_le_mul_of_nonneg_right a lp.le, mul_le_mul_of_nonneg_right b lq.le]

private theorem both_increase {a b p u q v : ℕ}
    (gt : a*p+b*u < a*q+b*v) (small : |gap q v - gap p u| < 1/2) :
    p < q ∧ u < v := by
  obtain ⟨l, r⟩ := abs_lt.mp small
  have pq : p < q := by
    by_contra! bad
    have uv : u < v := by
      by_contra! le
      exact not_le_of_gt gt (Nat.add_le_add (Nat.mul_le_mul_left a bad) (Nat.mul_le_mul_left b le))
    have h : (p:ℝ) ≥ q := by exact_mod_cast bad
    have k : 1 + (u:ℝ) ≤ v := by exact_mod_cast (show 1+u ≤ v by omega)
    have lp : 0 < Real.log 2 := by linarith [lower2]
    have lq : 0 < Real.log 3 := by linarith [lower3]
    unfold gap at l
    linarith only [l, lower3, mul_le_mul_of_nonneg_right h lp.le, mul_le_mul_of_nonneg_right k lq.le]
  exact ⟨pq, lt_of_not_ge fun le => not_le.mpr r (shift_bound pq le)⟩

private theorem narrow {a b p u : ℕ} (h : 0 < a+b) (small : |gap p u| < 1/2) :
    p ≤ 2*(a*p+b*u) := by
  by_cases pa : 0 < a
  · have : 1*p ≤ a*p := Nat.mul_le_mul_right p pa
    omega
  have pb : 1*u ≤ b*u := Nat.mul_le_mul_right u (by omega)
  suffices p ≤ 2*u by omega
  by_contra! bad
  have h3 : Real.log 3 ≤ 2*Real.log 2 := by
    have c := Real.log_le_log (by norm_num) (by norm_num : (3:ℝ) ≤ 2^2)
    rw [Real.log_pow] at c
    simpa using c
  have lt : 2*(u:ℝ)+1 ≤ p := by exact_mod_cast bad
  have lp : 0 < Real.log 2 := by linarith [lower2]
  have aux := (abs_lt.mp small).2
  unfold gap at aux
  linarith only [aux, lower2, mul_le_mul_of_nonneg_right lt lp.le,
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg u : (0:ℝ) ≤ u)]

/-- Difference of two lattice points in an H by 1/(4H) rectangle. -/
structure Increment (a b H d : ℕ) (e : ℝ) : Prop where
  pos : 0 < d
  le : d ≤ H
  error : 4*H*|e| < 1
  lift : ∃ p u, 0 < p ∧ d = a*p+b*u ∧ e = gap p u

theorem increment {a b H i j p u q v : ℕ} (hi : i = a*p+b*u) (hj : j = a*q+b*v)
    (lt : i < j) (le : j ≤ i+H) (small : 4*H*|gap q v - gap p u| < 1) :
    Increment a b H (j-i) (gap q v - gap p u) := by
  have hp : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have near : |gap q v - gap p u| < 1/2 := by
    nlinarith only [small, mul_le_mul_of_nonneg_right hp (abs_nonneg (gap q v - gap p u))]
  rw [hi, hj] at lt
  obtain ⟨pq, uv⟩ := both_increase lt near
  refine ⟨by omega, by omega, small, q-p, v-u, by omega, ?_, ?_⟩
  · apply Nat.sub_eq_of_eq_add
    rw [hi, hj, add_add_add_comm, ← Nat.left_distrib, ← Nat.left_distrib,
      Nat.sub_add_cancel pq.le, Nat.sub_add_cancel uv.le]
  · unfold gap
    rw [Nat.cast_sub pq.le, Nat.cast_sub uv.le]
    ring


private theorem Increment.cross {a b H d r : ℕ} {e : ℝ}
    (h : Increment a b H d e) (le : r ≤ H) : |(r:ℝ)*e| < 1/4 := by
  have hr : (r:ℝ) ≤ H := by exact_mod_cast le
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
  linarith only [h.error, mul_le_mul_of_nonneg_right hr (abs_nonneg e)]

theorem Increment.collinear {a b H d r : ℕ} {e f : ℝ}
    (h : Increment a b H d e) (k : Increment a b H r f) (pos : 0 < a+b) :
    (d:ℝ)*f = r*e := by
  obtain ⟨p, u, _, hd, he⟩ := h.lift
  obtain ⟨q, v, _, hr, hf⟩ := k.lift
  let z := (q:ℤ)*u - (p:ℤ)*v
  have eq : (d:ℝ)*f-r*e = ((a:ℝ)*Real.log 3 + b*Real.log 2)*z := by
    rw [hd, he, hr, hf]
    unfold gap z
    push_cast
    ring
  have low : 1/2 ≤ (a:ℝ)*Real.log 3 + b*Real.log 2 := by
    have hp : (1:ℝ) ≤ a+b := by exact_mod_cast pos
    linarith only [hp, mul_le_mul_of_nonneg_left lower3 (Nat.cast_nonneg a : (0:ℝ) ≤ a),
      mul_le_mul_of_nonneg_left lower2 (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
  apply sub_eq_zero.mp
  by_cases same : z = 0
  · rw [eq, same, Int.cast_zero, mul_zero]
  have bound : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs same
  have lt : |(d:ℝ)*f-r*e| < 1/2 := by
    apply (abs_sub _ _).trans_lt
    linarith only [h.cross k.le, k.cross h.le]
  rw [eq, abs_mul, abs_of_nonneg (le_trans (by norm_num) low)] at lt
  linarith only [lt, mul_le_mul low bound (by norm_num) (le_trans (by norm_num) low)]

theorem Increment.separation {a b H d : ℕ} {e Q : ℝ}
    (h : Increment a b H d e) (pos : 0 < a+b) (short : 4096*(d:ℝ) ≤ Q^2) :
    1 ≤ Q^148 * |e| := by
  obtain ⟨p, u, pp, hd, he⟩ := h.lift
  have hp : (1:ℝ) ≤ H := by exact_mod_cast (h.pos.trans_le h.le)
  have near : |gap p u| < 1/2 := by
    rw [← he]
    nlinarith only [h.error, mul_le_mul_of_nonneg_right hp (abs_nonneg e)]
  have le : (p:ℝ) ≤ 2*d := by rw [hd]; exact_mod_cast narrow pos near
  have b : 2048*(p:ℝ) ≤ Q^2 := by linarith
  rw [he, show Q^148 = (Q^2)^74 by rw [← pow_mul]]
  exact (LogTwoThree.lower_bound pp u).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) b 74) (abs_nonneg _))

/-- A single short horizontal increment forces vertical separation
for every pair, even if their readings are far apart. -/
theorem Increment.vertical {a b H d r : ℕ} {e f Q : ℝ}
    (h : Increment a b H d e) (k : Increment a b H r f)
    (pos : 0 < a+b) (short : 4096*(d:ℝ) ≤ Q^2) :
    1 ≤ Q^148 * |f| := by
  rcases le_total r d with le | le
  · exact k.separation pos ((mul_le_mul_of_nonneg_left (by exact_mod_cast le) (by norm_num)).trans short)
  have eq := congrArg abs (h.collinear k pos)
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),
    abs_of_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ r)] at eq
  have b : |e| ≤ |f| := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast h.pos : (0:ℝ) < d)
    rw [eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (abs_nonneg _)
  exact (h.separation pos short).trans (mul_le_mul_of_nonneg_left b (by positivity))


/-- Whatever the size of the gap difference, it dominates a logarithmic
form whose first coefficient is at most twice the clock difference. -/
theorem lift_difference {a b p u q v : ℕ} (pos : 0 < a+b)
    (lt : a*p+b*u < a*q+b*v) :
    ∃ P U : ℕ, 0 < P ∧ P ≤ 2*(a*q+b*v - (a*p+b*u)) ∧
      |LogTwoThree.diff P U| ≤ |gap q v - gap p u| := by
  rcases lt_or_ge |gap q v - gap p u| (1/2) with near | far
  · obtain ⟨pq,uv⟩ := both_increase lt near
    have f : gap (q-p) (v-u) = gap q v - gap p u := by
      unfold gap
      rw [Nat.cast_sub pq.le,Nat.cast_sub uv.le]
      ring
    have bnd := narrow pos (show |gap (q-p) (v-u)| < 1/2 by rwa [f])
    rw [Nat.mul_sub, Nat.mul_sub] at bnd
    refine ⟨q-p,v-u,by omega,?_,?_⟩
    · have s := Nat.mul_le_mul_left a pq.le
      have t := Nat.mul_le_mul_left b uv.le
      omega
    change |gap (q-p) (v-u)| ≤ _
    exact le_of_eq (congrArg abs f)
  refine ⟨1,1,by decide,by omega,le_trans ?_ far⟩
  have z := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3/2)
  rw [Real.log_div (by norm_num) (by norm_num)] at z
  have le := Real.log_le_log (by norm_num) (by norm_num : (2:ℝ) ≤ 3)
  unfold LogTwoThree.diff
  rw [Nat.cast_one,one_mul,one_mul,abs_of_nonpos (sub_nonpos.mpr le)]
  linarith

end Periods
end ConjectureLab.Collatz
