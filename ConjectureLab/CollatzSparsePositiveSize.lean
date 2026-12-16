module

public import ConjectureLab.CollatzSparsePositiveBudget
public import ConjectureLab.CollatzSparsePositiveClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A bit bound on all paired prefixes

This argument does not require a first visit. It therefore controls
the work of the bounded decoder also when it reports failure.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements

noncomputable section

variable {n k i j t d x y a b : ℕ}

theorem height_le (size : x < 2^n) : h x ≤ n := by
  have z : (x:ℝ)+1 ≤ 2^n := by exact_mod_cast (show x+1 ≤ 2^n from size)
  exact (bits_mono (by positivity) z).trans_eq (bits_two n)

theorem height_by_odd (px : 0 < x) (t : ℕ) :
    h (orbit shortcut t x) ≤ h x + oddSteps t x := by
  have v : (oddSteps t x:ℝ) ≤ t := by exact_mod_cast oddSteps_le t x
  have u := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr gamma_range.1)
  have w := mul_le_mul_of_nonneg_right gamma_range.2 (Nat.cast_nonneg (α:=ℝ) (oddSteps t x))
  linarith only [h_counts px t,u,w]

theorem Path.elementary (e : Path i d x t) (px : 0 < x) (size : x < 2^n) :
    oddSteps t x + n ≤ 2^i*n := by
  induction e with
  | nil => simp [oddSteps]
  | @step i d x t b a front link w ih =>
    have u : (b:ℝ) ≤ h (orbit shortcut t x) := by
      simpa using length_cost (l:=0) (x:=orbit shortcut t x) (t:=b)
        (by simpa using Nat.le_of_dvd (Nat.succ_pos _) w.divides)
    have cap : b ≤ n + oddSteps t x := by
      exact_mod_cast (show (b:ℝ) ≤ n + oddSteps t x by
        linarith only [u,height_by_odd px t,height_le size])
    have old := ih px size
    rw [oddSteps_add,w.odds,pow_succ',mul_assoc]
    omega

theorem Path.estimate (e : Path i d x t) (input : IntervalInput) (px : 0 < x) (few : i ≤ k) :
    Bound k (forward x t) := by
  intro m pm
  obtain ⟨E,card,f⟩ := exceptional input m
  have hn := h_nonneg x
  have hi := factor_bits (by positivity) m 12 _
    (f.forward card _ (few.trans (cover_count pm k)) px e)
  norm_num only [Nat.cast_ofNat] at hi
  unfold forward
  linarith only [hi,slope_pos]

theorem Path.bounded (e : Path i d x t) (input : IntervalInput) (px : 0 < x)
    (size : x < 2^n) (few : i ≤ k) : oddSteps t x + n ≤ budget n k := by
  have old := (e.elementary px size).trans
    (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) few))
  unfold budget exponent
  split
  · exact old
  next nz =>
    have val := (e.estimate input px few).saved (forward_nonneg _ _) (Nat.pos_of_ne_zero nz)
    have new := clock_budget px size val (oddSteps_le t x)
    rcases le_total k (groupCount (71*k) (10*saving k)) with le|le
    · rwa [min_eq_left le]
    rwa [min_eq_right le]

theorem state_upper (x t : ℕ) : orbit shortcut t x ≤ 2^oddSteps t x * x := by
  induction t generalizing x with
  | zero => simp [orbit,oddSteps]
  | succ t ih =>
    rw [orbit,oddSteps]
    apply (ih (shortcut x)).trans
    by_cases p : x%2=0
    · rw [ite_eq_left p,shortcut,ite_eq_left p]
      simp only [add_zero]
      exact Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    rw [ite_eq_right p,shortcut,ite_eq_right p]
    rw [pow_add]
    simp only [pow_one]
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

theorem state_strict (size : x < 2^n) (t : ℕ) :
    orbit shortcut t x < 2^(oddSteps t x+n) := by
  rw [pow_add]
  exact (state_upper _ _).trans_lt (Nat.mul_lt_mul_of_pos_left size (Nat.two_pow_pos _))

theorem Path.state_size (e : Path i d x t) (input : IntervalInput) (px : 0 < x)
    (size : x < 2^n) (few : i ≤ k) (le : j ≤ t) :
    orbit shortcut j x < 2^budget n k := by
  refine (state_strict size j).trans_le (Nat.pow_le_pow_right (by decide) ?_)
  exact (Nat.add_le_add_right (oddSteps_mono le x) n).trans (e.bounded input px size few)

theorem scaled_upper (x t : ℕ) :
    2^t*orbit shortcut t x ≤ 2^(2*oddSteps t x)*x := by
  induction t generalizing x with
  | zero => simp [orbit,oddSteps]
  | succ t ih =>
    rw [orbit,oddSteps,pow_succ',mul_assoc]
    apply (Nat.mul_le_mul_left 2 (ih (shortcut x))).trans
    rw [mul_left_comm]
    by_cases p : x%2=0
    · rw [ite_eq_left p,shortcut,ite_eq_left p]
      simp only [add_zero]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [ite_eq_right p,shortcut,ite_eq_right p]
    rw [mul_add,pow_add]
    simp only [mul_one]
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by norm_num; omega)

theorem shortcut_time (px : 0 < x) (size : x < 2^n) (t : ℕ) :
    t < 2*oddSteps t x+n := by
  have h := (Nat.le_mul_of_pos_right (2^t) (shortcut_positive px t)).trans (scaled_upper x t)
  have a := h.trans_lt (Nat.mul_lt_mul_of_pos_left size (Nat.two_pow_pos _))
  rw [← pow_add] at a
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp a

theorem Path.time_size (e : Path i d x t) (input : IntervalInput) (px : 0 < x)
    (size : x < 2^n) (few : i ≤ k) :
    t + n < 2*budget n k ∧ t + oddSteps t x + 2*n < 3*budget n k := by
  have a := shortcut_time px size t
  have b := e.bounded input px size few
  omega

theorem all_prefixes (input : IntervalInput) (px : 0 < x) (size : x < 2^n)
    (few : count x t ≤ k) :
    oddSteps t x + n ≤ budget n k ∧ t + n < 2*budget n k ∧
      ∀ j ≤ t, orbit shortcut j x < 2^budget n k := by
  obtain ⟨d,e⟩ := Path.of_word x t
  exact ⟨e.bounded input px size few,(e.time_size input px size few).1,
    fun _ le => e.state_size input px size few le⟩

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
