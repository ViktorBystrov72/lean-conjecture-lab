module

public import ConjectureLab.LogTwoThreeKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A pair of signed remainders for log 2 and log 3

Use kernels (9-x) h(x)^(2n) and -x (9-x) h(x)^(2n). Both have
nonnegative constant coefficient. Their integrals on [8,9] have
opposite strict signs. This lets us exclude the zero integer without
a lower estimate for the integrals.
-/

@[expose] public section
namespace ConjectureLab
namespace LogTwoThree

private theorem simple_series : Series 1 (fun x => 9 - x) := by
  rw [show (fun x : ℝ => 9-x) = (fun x => term 0 0 9 x + term 1 0 1 x) by
    funext; simp [term, sub_eq_add_neg]]
  exact .add (.mono _ _ _ (by decide)) (.mono _ _ _ (by decide))

private theorem neg_series : Series 1 (fun x => -x) := by
  rw [show (fun x : ℝ => -x) = term 1 0 1 by funext; simp [term]]
  exact .mono _ _ _ (by decide)

private theorem kernel_height (n : ℕ) : kernel (-8)^(2*n) ≤ (2:ℝ)^(54*n) := by
  rw [kernel_eval, pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

private theorem weight_bound {x : ℝ} (lo : 8 ≤ x) (hi : x ≤ 12) (n : ℕ) :
    |(9-x)*kernel x^(2*n)| * 1500^(2*n) ≤ 3 := by
  rw [abs_mul, abs_pow, mul_assoc, ← mul_pow]
  have a : |9-x| ≤ 3 := abs_le.mpr ⟨by linarith, by linarith⟩
  have b : |kernel x| * 1500 ≤ 1 := (le_div_iff₀ (by norm_num)).mp (kernel_bound lo hi)
  have c := pow_le_pow_left₀ (by positivity) b (2*n)
  rw [one_pow] at c
  simpa using mul_le_mul a c (by positivity) (by norm_num)

private structure Signed (n : ℕ) (g : ℝ) (f : ℝ → ℝ) : Prop where
  series : Series (10*n+2) f
  height : f (-8) ≤ 136 * 2^(54*n)
  small : ∀ x : ℝ, 8 ≤ x → x ≤ 12 → |f x/x| * 1500^(2*n) ≤ 3
  left : ∀ x : ℝ, 8 < x → x < 9 → (0 ≤ g → 0 < f x/x) ∧ (g < 0 → f x/x < 0)
  right : ∀ x : ℝ, 9 < x → x < 12 → (0 ≤ g → f x/x ≤ 0) ∧ (g < 0 → 0 ≤ f x/x)

private theorem signed (n : ℕ) (g : ℝ) : ∃ f, Signed n g f := by
  have s := simple_series.mul (kernel_series.pow (2*n))
  have pos (x : ℝ) (hx : 8 < x) (hy : x < 9) : 0 < (9-x)*kernel x^(2*n) := by
    rw [pow_mul]
    exact mul_pos (by linarith) (pow_pos (sq_pos_of_ne_zero (kernel_ne hx hy)) _)
  have neg (x : ℝ) (hx : 9 < x) : (9-x)*kernel x^(2*n) ≤ 0 := by
    rw [pow_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rcases le_or_gt 0 g with sign | sign
  · refine ⟨fun x => (9-x)*kernel x^(2*n), s.weaken (by omega), ?_, ?_, ?_, ?_⟩
    · exact mul_le_mul (by norm_num) (kernel_height n) (by rw [pow_mul]; positivity) (by norm_num)
    · intro x lo hi
      have xp : 0 < x := by linarith
      rw [abs_div, abs_of_pos xp, div_mul_eq_mul_div, div_le_iff₀ xp]
      exact (weight_bound lo hi n).trans (by linarith)
    · intro x lo hi
      exact ⟨fun _ => div_pos (pos x lo hi) (by linarith), fun e => (not_lt.mpr sign e).elim⟩
    · intro x lo _
      exact ⟨fun _ => div_nonpos_of_nonpos_of_nonneg (neg x lo) (by linarith),
        fun e => (not_lt.mpr sign e).elim⟩
  have cancel (x y : ℝ) (xp : 0 < x) : -x*y/x = -y := by field_simp
  refine ⟨fun x => -x*((9-x)*kernel x^(2*n)), (neg_series.mul s).weaken (by omega),
    ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, show -(-8:ℝ) * (9 - -8) = 136 by norm_num]
    exact mul_le_mul_of_nonneg_left (kernel_height n) (by norm_num)
  · intro x lo hi
    rw [cancel x _ (by linarith), abs_neg]
    exact weight_bound lo hi n
  · intro x lo hi
    rw [cancel x _ (by linarith)]
    exact ⟨fun e => (not_lt.mpr e sign).elim, fun _ => neg_neg_of_pos (pos x lo hi)⟩
  · intro x lo _
    rw [cancel x _ (by linarith)]
    exact ⟨fun e => (not_lt.mpr e sign).elim, fun _ => neg_nonneg.mpr (neg x lo)⟩


/-- The discrepancy between the two logarithms. -/
noncomputable def diff (p u : ℕ) : ℝ := p * Real.log 2 - u * Real.log 3

theorem node_logs :
    Real.log 9 - Real.log 8 = 2 * Real.log 3 - 3 * Real.log 2 ∧
    Real.log 12 - Real.log 9 = 2 * Real.log 2 - Real.log 3 := by
  rw [show (8:ℝ) = 2^3 by norm_num, show (9:ℝ) = 3^2 by norm_num,
    show (12:ℝ) = 2^2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  constructor <;> ring

private theorem cleared_diff {D : ℕ} {f F : ℝ → ℝ} {A : ℝ}
    (h : Primitive D f F A) (p u : ℕ) :
    ∃ z : ℤ, (D:ℝ) * (((p:ℝ)-2*u)*(F 9-F 8) + (2*(p:ℝ)-3*u)*(F 12-F 9) -
      A * diff p u) = z := by
  obtain ⟨a, ha⟩ := h.integer 8 (.inl rfl)
  obtain ⟨b, hb⟩ := h.integer 9 (.inr (.inl rfl))
  obtain ⟨c, hc⟩ := h.integer 12 (.inr (.inr rfl))
  have r : diff p u =
      ((p:ℝ)-2*u)*(Real.log 9 - Real.log 8) + (2*(p:ℝ)-3*u)*(Real.log 12 - Real.log 9) := by
    rw [node_logs.1, node_logs.2]
    unfold diff
    ring
  refine ⟨((p:ℤ)-2*u)*(b-a)+(2*(p:ℤ)-3*u)*(c-b), ?_⟩
  push_cast
  rw [← ha, ← hb, ← hc, r]
  ring

private theorem slopes {D : ℕ} {f F : ℝ → ℝ} {A : ℝ} (h : Primitive D f F A)
    {a b : ℝ} (pos : 0 < a) (ord : a < b) :
    ∃ x, a < x ∧ x < b ∧ F b - F a = f x/x * (b-a) := by
  obtain ⟨x, ⟨lo, hi⟩, he⟩ := exists_hasDerivAt_eq_slope F (fun t => f t/t) ord
    (fun t ht => (h.deriv t (pos.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => h.deriv t (pos.trans ht.1))
  exact ⟨x, lo, hi, ((eq_div_iff (sub_pos.mpr ord).ne').mp he).symm⟩

/-- An integral linear form with a controlled, strictly signed error. -/
structure Form (n p u D : ℕ) (A K : ℝ) : Prop where
  pos : 0 < D
  size : D ≤ 4^(10*n+2)
  lower : 0 ≤ A
  upper : A ≤ 136 * 2^(54*n)
  bound : |K| * 1500^(2*n) ≤ 12 * p
  cleared : ∃ z : ℤ, z ≠ 0 ∧ (D:ℝ) * (K - A * diff p u) = z

theorem form_of_clears (n p u : ℕ) (lo : p < 2*u) (hi : 3*u ≤ 2*p)
    {D : ℕ} (dp : 0 < D) (db : D ≤ 4^(10*n+2)) (clr : Clears D (10*n+2)) :
    ∃ A K, Form n p u D A K := by
  obtain ⟨f, hf⟩ := signed n (diff p u)
  obtain ⟨F, A, h⟩ := hf.series.primitive clr
  obtain ⟨x, xl, xr, hx⟩ := slopes h (by norm_num : (0:ℝ) < 8) (by norm_num : (8:ℝ) < 9)
  obtain ⟨y, yl, yr, hy⟩ := slopes h (by norm_num : (0:ℝ) < 9) (by norm_num : (9:ℝ) < 12)
  rw [show (9:ℝ)-8 = 1 by norm_num, mul_one] at hx
  rw [show (12:ℝ)-9 = 3 by norm_num] at hy
  have l : (p:ℝ) < 2*u := by exact_mod_cast lo
  have r : 3*(u:ℝ) ≤ 2*p := by exact_mod_cast hi
  let c := (p:ℝ)-2*u
  let d := 2*(p:ℝ)-3*u
  have cp : c < 0 := sub_neg.mpr l
  have dp' : 0 ≤ d := sub_nonneg.mpr r
  let K := c*(F 9 - F 8) + d*(F 12 - F 9)
  refine ⟨A, K, dp, db, h.lower, h.upper.trans hf.height, ?_, ?_⟩
  · have cl : |c| ≤ (p:ℝ) := by rw [abs_of_neg cp]; unfold c; linarith
    have dl : |d| ≤ (p:ℝ) := by rw [abs_of_nonneg dp']; unfold d; linarith
    have sx := hf.small x xl.le (by linarith)
    have sy := hf.small y (by linarith) yr.le
    have cx := mul_le_mul cl sx (by positivity) (by positivity)
    have dy := mul_le_mul dl sy (by positivity) (by positivity)
    unfold K
    rw [hx, hy]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity : (0:ℝ) ≤ 1500^(2*n))).trans
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    linarith only [cx, dy]
  · obtain ⟨z, hz⟩ := cleared_diff h p u
    refine ⟨z, ?_, hz⟩
    intro zero
    rw [zero, Int.cast_zero] at hz
    have eq : K = A * diff p u := sub_eq_zero.mp
      ((mul_eq_zero.mp hz).resolve_left (by exact_mod_cast dp.ne'))
    have sign := hf.left x xl xr
    have sign' := hf.right y yl yr
    unfold K at eq
    rw [hx, hy] at eq
    rcases le_or_gt 0 (diff p u) with sg | sg
    · have lt := add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos cp (sign.1 sg))
        (mul_nonpos_of_nonneg_of_nonpos dp' (mul_nonpos_of_nonpos_of_nonneg
          (sign'.1 sg) (by norm_num : (0:ℝ) ≤ 3)))
      exact (ne_of_lt (lt.trans_le (mul_nonneg h.lower sg))) eq
    have gt := add_pos_of_pos_of_nonneg (mul_pos_of_neg_of_neg cp (sign.2 sg))
      (mul_nonneg dp' (mul_nonneg (sign'.2 sg) (by norm_num : (0:ℝ) ≤ 3)))
    exact (ne_of_gt ((mul_nonpos_of_nonneg_of_nonpos h.lower sg.le).trans_lt gt)) eq

theorem form (n p u : ℕ) (lo : p < 2*u) (hi : 3*u ≤ 2*p) :
    ∃ D A K, Form n p u D A K := by
  obtain ⟨D, dp, db, clr⟩ := denominator (10*n+2)
  exact ⟨D,form_of_clears n p u lo hi dp db clr⟩

end LogTwoThree
end ConjectureLab
