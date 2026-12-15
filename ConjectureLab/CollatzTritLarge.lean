module

public import ConjectureLab.CollatzTritHorizon
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional extension of the observation horizon at a higher floor
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

open Real Periods Joint Savings InverseMass ResidueBounds

open LogTwoThree LogTwoThree.Digits

theorem large_endpoints :
    1/100000000000 ≤ diff 10439860591 6586818670 ∧ diff 103768467013 65470613321 < 0 := by
  have v := enclosure 96
  rw [show binary 96 = 125573666586150569315490533898 by decide +kernel] at v
  obtain ⟨a,b⟩ := v
  unfold diff
  push_cast at a b ⊢
  constructor <;> linarith only [a,b,log_two_gt_d9]

theorem large_farey (l : t < 114208327604) (g : 0 < diff t d) :
    (t:ℝ) < 3*2^69*diff t d := by
  obtain ⟨a,b⟩ := large_endpoints
  unfold diff at g a b ⊢
  push_cast at a b
  have q : 0 < t := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    rw [Nat.cast_zero,zero_mul,zero_sub] at g
    exact (not_lt_of_ge (neg_nonpos.mpr (by positivity : (0:ℝ) ≤ d*log 3))) g
  have z : 103768467013*d < 65470613321*t := by
    by_contra! h
    have e : (65470613321:ℝ)*t ≤ 103768467013*d := by exact_mod_cast h
    linarith only [g,mul_le_mul_of_nonneg_right e (log_nonneg (by norm_num : (1:ℝ) ≤ 3)),
      mul_neg_of_pos_of_neg (by positivity : (0:ℝ) < t) b]
  have w : 10439860591*d ≤ 6586818670*t := by
    by_contra! h
    omega
  have u : (10439860591:ℝ)*d ≤ 6586818670*t := by exact_mod_cast w
  linarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_right u (log_nonneg (by norm_num : (1:ℝ) ≤ 3)),
    show (0:ℝ)<t by positivity]

/-- No external computation is needed when the floor holds on the segment itself. -/
theorem large_broad (l : n+1 < 114208327604) (h : ∀ i ≤ n, 2^69 ≤ orbit shortcut i x) :
    Broad n x := by
  by_contra w
  obtain ⟨t,d,_,u,g,r⟩ := high_word (by positivity : 0 < 2^69) h w
  push_cast at r
  linarith only [r,large_farey (u.trans_lt l) g]

/-- Any verification below the indicated floor can be supplied explicitly. -/
theorem conditional (verified : ∀ x : ℕ, 0 < x → x < 2^69 → ReachesOne step x)
    (p : 0 < x) (m : ¬ReachesOne step x) (l : n+1 < 114208327604) :
    Broad n x := by
  apply large_broad l
  intro i _
  by_contra! h
  obtain ⟨j,e⟩ := (reachesOne_iff_shortcut _).mp (verified _ (shortcut_positive p i) h)
  exact m ((reachesOne_iff_shortcut _).mpr ⟨i+j,by rw [shortcut_orbit_add,e]⟩)

end
end ConjectureLab.Collatz.LeadTrit
