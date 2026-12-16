module

public import ConjectureLab.CollatzCarrierDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous dyadic thresholds in a high Collatz excursion

Two values close to possibly different levels on one dyadic grid
must belong to the same chain of halvings, as long as the intervening
states are high. Both an all-length and a finite precision test are given.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Levels

open Real Periods Joint ResidueBounds
noncomputable section

variable {x M t m a b B : ℕ} {c ε η : ℝ}

/-- Logarithmic tolerance on m-th powers, with grid origin c. -/
def Near (m : ℕ) (c ε : ℝ) (x a : ℕ) : Prop :=
  |m * log x - c - a * log 2| ≤ ε

def Clear (B : ℕ) (η : ℝ) : Prop :=
  ∀ p, 0 < p → p ≤ B → ∀ q, η < |LogTwoThree.diff p q|

theorem uniform (h : 0 ≤ η) (l : 16*(B:ℝ)^15*η < 1) : Clear B η := by
  intro p e f q
  have v := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ p)
      (Nat.cast_le.mpr f) 15) (by norm_num : (0:ℝ) ≤ 16)) h
  exact lt_of_mul_lt_mul_left ((v.trans_lt l).trans_le (LogTwoThree.uniform_bound e q))
    (by positivity)

theorem finite (w : B < 2^2049) (l : 256*(B:ℝ)^3*η^2 < 1) : Clear B η := by
  intro p e f q
  have v := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ p)
      (Nat.cast_le.mpr f) 3) (by norm_num : (0:ℝ) ≤ 256)) (sq_nonneg η)
  apply lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _)
  exact lt_of_mul_lt_mul_left ((v.trans_lt l).trans_le
    (LogTwoThree.finite_bound e (f.trans_lt w) q)) (by positivity)

theorem Near.halvings (start : Near m c ε x a) (stop : Near m c ε (orbit shortcut t x) b)
    (px : 0 < x) (pm : 0 < m) (pM : 0 < M) (high : ∀ i < t, M ≤ orbit shortcut i x)
    (size : 2*m*t ≤ B) (cost : m * (t:ℝ) / (3*M) + 2*ε ≤ η)
    (small : η < log 2) (clear : Clear B η) : oddSteps t x = 0 := by
  by_contra! ne
  have u : 0 < oddSteps t x := by omega
  have e := LeadTrit.price pM high
  have ep := error_nonneg px t
  have lev : errorTerm t x ≤ t / (3*(M:ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  have h := mul_le_mul_of_nonneg_left lev (Nat.cast_nonneg (α:=ℝ) m)
  rw [← mul_div_assoc,error_gap,gap] at h
  rw [error_gap,gap] at ep
  have h0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ep
  obtain ⟨s₁,s₂⟩ := abs_le.mp start
  obtain ⟨f₁,f₂⟩ := abs_le.mp stop
  have r : |((m:ℝ)*t+b-a)*log 2-m*oddSteps t x*log 3| ≤ η := by
    rw [abs_le]
    have w : 0 ≤ m * (t:ℝ) / (3*M) := by positivity
    constructor <;> linarith only [h,h0,s₁,s₂,f₁,f₂,cost,w]
  have gt : log (2:ℝ) < log 3 := log_lt_log (by norm_num) (by norm_num)
  have lt : log (3:ℝ) < 2*log 2 := by
    have v := log_lt_log (by norm_num : (0:ℝ) < 3) (by norm_num : (3:ℝ) < 2^2)
    rw [log_pow] at v
    norm_num at v
    exact v
  have q : (1:ℝ) ≤ m*oddSteps t x := by exact_mod_cast Nat.mul_pos pm u
  have lo : a < m*t+b := by
    by_contra! w
    have k : (m:ℝ)*t+b ≤ a := by exact_mod_cast w
    linarith only [(abs_le.mp r).1,small,gt,
      mul_le_mul_of_nonneg_right k Carrier.log_two_pos.le,
      mul_le_mul_of_nonneg_right q (Carrier.log_two_pos.trans gt).le]
  let p := m*t+b-a
  have ce : (p:ℝ) = m*(t:ℝ)+b-a := by
    rw [Nat.cast_sub lo.le,Nat.cast_add,Nat.cast_mul]
  have hi : p ≤ 2*m*oddSteps t x := by
    by_contra! w
    have k : (2:ℝ)*m*oddSteps t x+1 ≤ p := by exact_mod_cast w
    rw [ce] at k
    linarith only [(abs_le.mp r).2,small,
      mul_le_mul_of_nonneg_right k Carrier.log_two_pos.le,
      mul_le_mul_of_nonneg_left lt.le (show (0:ℝ) ≤ m*oddSteps t x by positivity)]
  have final := clear p (Nat.sub_pos_of_lt lo)
    (hi.trans ((Nat.mul_le_mul_left _ (oddSteps_le t x)).trans size)) (m*oddSteps t x)
  rw [LogTwoThree.diff,ce,Nat.cast_mul] at final
  exact r.not_gt final

/-- A second near-threshold visit after an odd input forces a low
state strictly before it. -/
theorem Near.dip (start : Near m c ε x a) (stop : Near m c ε (orbit shortcut t x) b)
    (px : 0 < x) (odd : x%2 = 1) (pos : 0 < t) (pm : 0 < m) (pM : 0 < M)
    (size : 2*m*t ≤ B) (cost : m * (t:ℝ) / (3*M) + 2*ε ≤ η)
    (small : η < log 2) (clear : Clear B η) :
    ∃ i < t, orbit shortcut i x < M := by
  by_contra! high
  have e := start.halvings stop px pm pM high size cost small clear
  cases t with
  | zero => omega
  | succ t => simp [oddSteps,odd] at e

/-- Charge the bits beyond the low-state threshold to the time gap. -/
theorem Near.length (start : Near m c ε x a) (stop : Near m c ε (orbit shortcut t x) b)
    (px : 0 < x) (odd : x%2 = 1) (pos : 0 < t) (pm : 0 < m) (pM : 0 < M)
    (size : 2*m*t ≤ B) (cost : m * (t:ℝ) / (3*M) + 2*ε ≤ η)
    (small : η < log 2) (clear : Clear B η) :
    x < 2^t * M := by
  obtain ⟨i,h,l⟩ := start.dip stop px odd pos pm pM size cost small clear
  calc
    x ≤ 3^oddSteps i x * x := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    _ ≤ 2^i * orbit shortcut i x := (shortcut_envelope i x).1
    _ < 2^i * M := Nat.mul_lt_mul_of_pos_left l (Nat.two_pow_pos i)
    _ ≤ 2^t * M := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.le)

end
end ConjectureLab.Collatz.Levels
