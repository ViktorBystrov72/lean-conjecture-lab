module

public import ConjectureLab.CollatzSparsePositive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An elementary alternative for the exponent of a run budget

A prefix with i pairs and d odd steps satisfies
 17d + 29n ≤ 29n (46/29)^i
for starts below 2^n. The bound is independent of the interval theorem.
We use the same interface for this and the asymptotically smaller bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive

open HeightIncrements

noncomputable section

variable {x y i k t d n j b c a : ℕ}

theorem gamma_fine : gamma < 46/29 := by
  have h := Real.log_lt_log (by positivity) (show (3:ℝ)^29 < 2^46 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  norm_num at h
  exact (div_lt_iff₀ HeightGrid.log_two_pos).mpr (by linarith only [h])

theorem height_ratio (px : 0 < x) (t : ℕ) :
    h (orbit shortcut t x) ≤ h x + 17/29*(oddSteps t x:ℝ) := by
  have v : (oddSteps t x:ℝ) ≤ t := by exact_mod_cast oddSteps_le t x
  have u := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr gamma_range.1)
  have w := mul_le_mul_of_nonneg_right gamma_fine.le (Nat.cast_nonneg (α:=ℝ) (oddSteps t x))
  linarith only [h_counts px t,u,w]

theorem Path.geometric (e : Path i d x t) (px : 0 < x) (size : x < 2^n) :
    17*(oddSteps t x:ℝ)+29*n ≤ 29*n*(46/29:ℝ)^i := by
  induction e with
  | nil => simp [oddSteps]
  | @step i d x t b a front link w ih =>
    have u : (b:ℝ) ≤ h (orbit shortcut t x) := by
      simpa using length_cost (l:=0) (x:=orbit shortcut t x) (t:=b)
        (by simpa using Nat.le_of_dvd (Nat.succ_pos _) w.divides)
    rw [oddSteps_add,w.odds,Nat.cast_add,pow_succ]
    linarith only [ih px size,u,height_ratio px t,height_le size]

theorem cubed (i : ℕ) : (46/29:ℝ)^i ≤ 2^groupCount (2*i) 3 := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3≠0)).mp
  rw [← pow_mul,← pow_mul,mul_comm i,pow_mul,mul_comm (groupCount _ _)]
  have a := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (46/29:ℝ)^3)
    (by norm_num : (46/29:ℝ)^3 ≤ 2^2) i
  rw [← pow_mul (2:ℝ) 2 i] at a
  exact a.trans (pow_le_pow_right₀ (by norm_num) (cover_count (by decide : 0<3) (2*i)))

/-- A purely elementary exponent. -/
def elementaryExponent (k : ℕ) := min k (1+groupCount (2*k) 3)

/-- Best of the two proved exponents. -/
def jointExponent (k : ℕ) := min (elementaryExponent k) (exponent k)

def RunBound (k b : ℕ) : Prop :=
  ∀ ⦃x i d t n : ℕ⦄, Path i d x t → 0 < x → x < 2^n → i ≤ k →
    oddSteps t x+n ≤ 2^b*n

theorem RunBound.better (f : RunBound k b) (g : RunBound k c) : RunBound k (min b c) := by
  rcases le_total b c with h|h
  · rwa [min_eq_left h]
  rwa [min_eq_right h]

theorem elementary_run_bound (k : ℕ) : RunBound k (elementaryExponent k) := by
  apply RunBound.better
  · intro x i d t n path px size few
    exact (path.elementary px size).trans
      (Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide) few))
  intro x i d t n path px size few
  have e := path.geometric px size
  have u := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 46/29) few).trans (cubed k)
  have a := mul_le_mul_of_nonneg_left u (by positivity : (0:ℝ) ≤ 29*n)
  have l := one_le_pow₀ (n:=groupCount (2*k) 3) (by norm_num : (1:ℝ) ≤ 2)
  have h := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α:=ℝ) n)
  apply Nat.cast_le (α:=ℝ) |>.mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add,pow_one]
  linarith only [a,e,h,Nat.cast_nonneg (α:=ℝ) n]

theorem joint_run_bound (input : IntervalInput) (k : ℕ) : RunBound k (jointExponent k) :=
  (elementary_run_bound k).better (fun _ _ _ _ _ path px size few =>
    path.bounded input px size few)

theorem RunBound.sizes (f : RunBound k b) (path : Path i d x t)
    (px : 0 < x) (size : x < 2^n) (few : i ≤ k) :
    oddSteps t x+n ≤ 2^b*n ∧ t+n < 2*(2^b*n) ∧
      ∀ s ≤ t, orbit shortcut s x < 2^(2^b*n) := by
  have base := f path px size few
  refine ⟨base,by have := shortcut_time px size t; omega,?_⟩
  intro s le
  exact (state_strict size s).trans_le (Nat.pow_le_pow_right (by decide)
    ((Nat.add_le_add_right (oddSteps_mono le x) n).trans base))

theorem RunBound.clock (f : RunBound k b) (clock : Delays.Clock x t d)
    (size : x < 2^n) (few : PrefixRuns.count t x ≤ k) :
    d+n ≤ 2^b*n ∧ t+n < 2*(2^b*n) ∧ t+d+2*n < 3*(2^b*n) := by
  have le : d+n ≤ 2^b*n := by
    obtain ⟨u,y,ys,v,rfl,rfl,h,num⟩ := PrefixRuns.count_iff.mp ⟨clock,few⟩
    have sx : y < 2^n := (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos u)).trans_lt size
    obtain ⟨a,path⟩ := Path.of_word y v
    rw [← h.clock.path.2]
    exact f path h.pos sx (by rwa [chain_count h])
  have bound := shortcut_time clock.pos size t
  rw [clock.path.2] at bound
  omega

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive
