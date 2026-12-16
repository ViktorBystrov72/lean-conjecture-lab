import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The critical exponent and the tail estimate in SLAB_ENVELOPE.md

The normalized two-scale inequality controls the logarithm at the first
radius, even when no common scale-independent bound is known in advance.
-/

namespace OrourkeSofa.SlabEnvelope

noncomputable section

def a := (5*Real.sqrt 17-19)/8
def m := (Real.sqrt 17-1)/4
def p := 2+m
def u := m-1/2
def τ := (3+5*a)/2-m

theorem critical :
    0 < a ∧ a < 1/4 ∧ 1/2 < m ∧ m < 1 ∧ 0 < u ∧ 1 < τ ∧ τ < 2 ∧
    4*a^2+19*a=4 ∧ (2-a)*m=1+2*a ∧ 2*m^2+m=2 := by
  have r : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h : 4 < Real.sqrt 17 :=
    (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 4)).mpr (by norm_num)
  have k : Real.sqrt 17 < 21/5 := by nlinarith
  unfold τ u a m
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

/-- Both the radius powers and the amplitude powers match in both
terms of the upper estimate and in the lower bound from a triangle. -/
theorem balance :
    (3+5*a)/2-τ = m ∧ (3*a+τ*m)/2 = m ∧
    5/2+u = p ∧ 3/2+(p-u*m)/2 = p ∧
    1+2*a-(2-a)*m = 0 ∧ p-m = 2 := by
  have r : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  unfold τ p u a m
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> nlinarith

/-- Divide a two-scale estimate by P, with normalizer Q at the
next radius. The two comparisons allow upper bounds on the coefficients. -/
theorem normalize {X Y U V k P Q : ℝ} (hk : 0 ≤ k) (hp : 0 < P) (hq : 0 < Q)
    (hu : U ≤ P) (hv : V*Real.sqrt Q ≤ P) (step : X ≤ k*(U+V*Real.sqrt Y)) :
    X/P ≤ k*(1+Real.sqrt (Y/Q)) := by
  have e : Real.sqrt Y = Real.sqrt Q * Real.sqrt (Y/Q) := by
    rw [← Real.sqrt_mul hq.le, mul_div_cancel₀ _ hq.ne']
  apply (div_le_iff₀ hp).mpr
  refine step.trans ?_
  rw [e]
  have c := mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg (Y/Q))
  nlinarith only [mul_le_mul_of_nonneg_left hu hk,
    mul_le_mul_of_nonneg_left c hk]

/-- A single normalized step, with a floor at one to avoid log zero. -/
theorem log_step {x y k : ℝ} (hk : 1 ≤ k)
    (step : x ≤ k*(1+Real.sqrt y)) :
    Real.log (max 1 x) ≤ Real.log (2*k)+Real.log (max 1 y)/2 := by
  have h : 1 ≤ max 1 y := le_max_left _ _
  have h₀ : 0 < max 1 y := lt_of_lt_of_le zero_lt_one h
  have h₁ : 1 ≤ Real.sqrt (max 1 y) := by
    simp
  have h₂ := Real.sqrt_le_sqrt (le_max_right 1 y)
  have hp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have cap : max 1 x ≤ 2*k*Real.sqrt (max 1 y) := by
    apply max_le
    · nlinarith [mul_le_mul_of_nonneg_left h₁ hp.le]
    · exact step.trans (by nlinarith [mul_le_mul_of_nonneg_left h₁ hp.le,
        mul_le_mul_of_nonneg_left h₂ hp.le])
  rw [← Real.log_sqrt h₀.le, ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) cap

/-- The constant D can depend on the particular chain of radii.
The conclusion is independent of it. -/
theorem iterate {z : ℕ → ℝ} {K D t : ℝ}
    (hk : 0 ≤ K) (hd : 0 < D) (ht : t < 2)
    (step : ∀ n : ℕ, z n ≤ K+z (n+1)/2)
    (growth : ∀ n : ℕ, z n ≤ D*t^n) :
    z 0 ≤ 2*K := by
  have lower (n : ℕ) : 2^n*(z 0 - 2*K) ≤ z n - 2*K := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      linarith only [ih,step n]
  by_contra! bad
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.mpr bad) hd) (show t/2 < 1 by linarith)
  rw [div_pow,div_lt_div_iff₀ (by positivity) hd] at hn
  linarith only [lower n,growth n,hn,hk]

theorem uniform_bound {J : ℕ → ℝ} {k D t : ℝ}
    (hk : 1 ≤ k) (hd : 0 < D) (ht : t < 2)
    (step : ∀ n : ℕ, J n ≤ k*(1+Real.sqrt (J (n+1))))
    (growth : ∀ n : ℕ, Real.log (max 1 (J n)) ≤ D*t^n) :
    J 0 ≤ (2*k)^2 := by
  have h := iterate (Real.log_nonneg (show 1 ≤ 2*k by linarith)) hd ht
    (fun n => log_step hk (step n)) growth
  have hp : 0 < 2*k := by linarith
  refine (le_max_right 1 (J 0)).trans ?_
  rw [← Real.log_le_log_iff (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (by positivity), Real.log_pow]
  simpa using h

/-- On a chain of radii with log R(n+1) = t log R(n) + c,
a polynomial bound on J supplies the growth hypothesis. -/
theorem chain {x z : ℕ → ℝ} {t c H : ℝ}
    (ht : 1 < t) (hc : 0 ≤ c) (hh : 0 < H) (h₀ : 0 ≤ x 0)
    (next : ∀ n, x (n+1) = t*x n+c)
    (growth : ∀ n, z n ≤ H*(1+x n)) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, z n ≤ D*t^n := by
  let b := c/(t-1)
  have hb : 0 ≤ b := div_nonneg hc (by linarith)
  have scale : b*(t-1) = c := div_mul_cancel₀ c (by linarith)
  have eq (n : ℕ) : x n+b=(x 0+b)*t^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [next,pow_succ,← mul_assoc,← ih]
      linarith only [scale]
  refine ⟨H*(1+x 0+b), by positivity, fun n => ?_⟩
  refine (growth n).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hh.le
  linarith only [eq n,hb,one_le_pow₀ ht.le (n := n)]

/-- The normalized tail A at radii with log R_n = b^n log R₀
cannot decrease faster than every inverse power of log R_n. -/
theorem logarithmic_floor {A : ℕ → ℝ} {b k : ℝ}
    (hb : 1 < b) (ha : ∀ n, 0 ≤ A n) (step : ∀ n, A n ≤ k*A (n+1)) :
    ∃ d : ℕ, ∀ n : ℕ, A 0 ≤ (b^n)^d*A n := by
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt k hb
  have hp : 0 < b := lt_trans zero_lt_one hb
  refine ⟨d,fun n => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_pow,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left
      ((step n).trans (mul_le_mul_of_nonneg_right hd.le (ha _))) (by positivity))

/-- Work in log-radius. A witness at or beyond each starting point
attains the tail bound B for the normalized displacement G. -/
theorem witnesses {G B : ℝ → ℝ} {b k r : ℝ}
    (hr : 0 < r) (hb : 1 < b) (pos : 0 < B r)
    (nn : ∀ x, r ≤ x → 0 ≤ B x)
    (step : ∀ x, r ≤ x → B x ≤ k*B (b*x))
    (attain : ∀ x, r ≤ x → ∃ y, x ≤ y ∧ G y = B x) :
    ∃ (d : ℕ) (c : ℝ), 0 < c ∧ ∀ R : ℝ, ∃ y, R ≤ y ∧ c ≤ y^d*G y := by
  have large (n : ℕ) : r ≤ b^n*r := le_mul_of_one_le_left hr.le (one_le_pow₀ hb.le)
  obtain ⟨d,h⟩ := logarithmic_floor (A := fun n => B (b^n*r)) (k := k) hb
    (fun n => nn _ (large n)) (fun n => by
      rw [pow_succ',mul_assoc]
      exact step _ (large n))
  refine ⟨d,r^d*B r,by positivity,fun R => ?_⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/r) hb
  obtain ⟨y,hy,eq⟩ := attain _ (large n)
  refine ⟨y,((div_lt_iff₀ hr).mp hn).le.trans hy,?_⟩
  have u := h n
  rw [pow_zero,one_mul] at u
  rw [eq]
  calc
    _ ≤ r^d*((b^n)^d*B (b^n*r)) := mul_le_mul_of_nonneg_left u (by positivity)
    _ = (b^n*r)^d*B (b^n*r) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hr.le.trans (large n)) hy d) (nn _ (large n))

/-- Range of the positive root and the scale exponents used for the
mean square estimate. Strict inequality b < 3/11 leaves slack in T. -/
theorem window_range {b m : ℝ} (hb : a ≤ b) (hc : b ≤ 3/11)
    (hm : 0 < m) (root : 2*m^2+(1-5*b)*m-6*b=0) :
    3/4 < m ∧ m ≤ 1 ∧ (b < 3/11 → m < 1) ∧
    1 < (3+5*b)/2-m ∧ (3+5*b)/2-m < 2 ∧
    (3*b+((3+5*b)/2-m)*m)/2 = m ∧
    0 < (1/m-b)/2 ∧ (1/m-b)/2 < (1/m+b)/2 ∧ (1/m+b)/2 < 1 := by
  have h : 1/5 < a := by
    obtain ⟨ha,_,_,_,_,_,_,eq,_⟩ := critical
    by_contra! H
    nlinarith only [eq,H,mul_self_le_mul_self ha.le H]
  have bp : 0 < b := by linarith
  have lo : 3/4 < m := by
    by_contra! H
    nlinarith only [root,H,h,hb,mul_self_le_mul_self hm.le H,
      mul_le_mul_of_nonneg_right (h.le.trans hb) hm.le]
  have almost : 1 ≤ m → 3/11 ≤ b := by
    intro one
    have z := mul_nonneg (sub_nonneg.mpr one)
      (show 0 ≤ 2*m+3-5*b by linarith)
    nlinarith only [z,root]
  have hi : m ≤ 1 := by
    by_contra! bad
    have z := mul_pos (sub_pos.mpr bad) (show 0 < 2*m+3-5*b by linarith)
    nlinarith only [z,root,hc]
  have low : 1 < (3+5*b)/2-m := by
    by_contra! H
    have z := mul_nonneg (show 0 ≤ m-(1+5*b)/2 by linarith)
      (show 0 ≤ 2*m+2 by linarith)
    nlinarith only [root,hc,z]
  have x : 1 ≤ 1/m := (le_div_iff₀ hm).mpr (by linarith)
  have y : 1/m < 4/3 := (div_lt_iff₀ hm).mpr (by linarith)
  refine ⟨lo,hi,fun z => lt_of_not_ge fun e => z.not_ge (almost e),low,?_,?_,?_,?_,?_⟩
  all_goals linarith

/-- At the second endpoint both radius powers are one.
With P = A² R the remaining powers of A are positive. -/
theorem endpoint :
    let b : ℝ := 3/11
    let t : ℝ := 13/11
    let l : ℝ := 7/11
    let s : ℝ := 4/11
    (3+5*b)/2-t = 1 ∧ (3*b+t)/2 = 1 ∧
    (5:ℝ)/2-2 = 1/2 ∧ (3:ℝ)/2+2/2-2 = 1/2 ∧ s+l=1 ∧ s+b=l ∧ s<l ∧ l<1 := by
  norm_num

/-- Subtract the supporting plane at the left endpoint of the chord.
The two horizontal coordinates and the two slopes vary by at most D. -/
theorem plane {z w x t y u a b D : ℝ}
    (left : w+x*a+t*b ≤ z) (right : z ≤ w+y*a+u*b)
    (hx : |y-x| ≤ D) (ht : |u-t| ≤ D)
    (ha : |a| ≤ D) (hb : |b| ≤ D) :
    0 ≤ z-(w+x*a+t*b) ∧ z-(w+x*a+t*b) ≤ 2*D^2 := by
  have hd := (abs_nonneg a).trans ha
  have h₁ := mul_le_mul hx ha (abs_nonneg _) hd
  have h₂ := mul_le_mul ht hb (abs_nonneg _) hd
  rw [← abs_mul] at h₁ h₂
  constructor
  · exact sub_nonneg.mpr left
  · nlinarith only [right,(le_abs_self _).trans h₁,(le_abs_self _).trans h₂]

/-- On the shrunken triangle, test the translated supporting inequality
at offsets in both directions. -/
theorem local_slope {r T K Z X x : ℝ} (hr : 0 < r) (hz : 0 ≤ Z)
    (pos : Z+r*(X-x) ≤ K*r*T) (neg : Z-r*(X-x) ≤ K*r*T)
    (h : |x| ≤ K*T) : |X| ≤ 2*K*T := by
  rw [abs_le] at h ⊢
  constructor <;> apply le_of_mul_le_mul_left _ hr <;>
    nlinarith only [pos,neg,hz,mul_le_mul_of_nonneg_left h.1 hr.le,
      mul_le_mul_of_nonneg_left h.2 hr.le]

/-- The error on a double interval bounds the change of chord slope. -/
theorem chord {y z w b c H l : ℝ}
    (slope : z-y=2*l*b) (left : |y-(w-l*c)| ≤ H) (right : |z-(w+l*c)| ≤ H) :
    |l*(b-c)| ≤ H := by
  rw [abs_le] at left right ⊢
  constructor <;> linarith

theorem oscillation {y z w h b s H : ℝ} (step : |h| ≤ s)
    (first : |y-w| ≤ H) (last : |z-(w+h*b)| ≤ H) :
    |z-y| ≤ 2*H+s*|b| := by
  have u := mul_le_mul_of_nonneg_right step (abs_nonneg b)
  rw [← abs_mul] at u
  rw [abs_le] at first last u ⊢
  constructor <;> linarith

/-- A dyadic chain of slope norms. The growing errors sum at the
last scale and the decreasing errors at the first scale. -/
theorem dyadic {z : ℕ → ℝ} {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (n : ℕ) (step : ∀ j < n, z j ≤ z (j+1)+A*2^j+B/2^j) :
    z 0 ≤ z n + A*2^n+2*B := by
  have aux (i : ℕ) (hi : i ≤ n) :
      z 0 ≤ z i + A*(2^i-1) + 2*B - 2*B/2^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ]
      have e : 2*B/(2^i*2) = B/2^i := by field_simp
      rw [e]
      have h := ih (Nat.le_of_succ_le hi)
      rw [mul_div_assoc] at h
      linarith only [step i hi,h]
  have h := aux n le_rfl
  linarith only [h,ha,show 0 ≤ 2*B/2^n by positivity]

#print axioms critical
#print axioms balance
#print axioms normalize
#print axioms log_step
#print axioms iterate
#print axioms uniform_bound
#print axioms chain
#print axioms logarithmic_floor
#print axioms witnesses
#print axioms window_range
#print axioms endpoint
#print axioms plane
#print axioms local_slope
#print axioms chord
#print axioms oscillation
#print axioms dyadic

end
end OrourkeSofa.SlabEnvelope
