module

public import ConjectureLab.CollatzProfileMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local bounds for the signed change from one offset to the next
-/

@[expose] public section
namespace ConjectureLab.Collatz.Profiles

open Finset Filter Partners Frontier Savings Spectrum DyadicMin Increments InverseMass Periods
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

def change (n : ℕ) (c : ℤ) := profile n (c+1) - profile n c

theorem two_marks (l : 0 < d) (r : Optimal d s y z) (q : Optimal (d+1) t x z) :
    survival y * bonus y / 16 ≤ mark x - mark y ∧
      mark x - mark y ≤ survival x / 3 := by
  have u : ¬3 ∣ z := by
    rw [← r.path.1]
    exact unit_target (by rw [r.path.2]; exact l)
  obtain ⟨_,a⟩ := opt_at (Nat.succ_pos d) u
  obtain ⟨m,b⟩ := Increments.diff_bounds l r
  rw [(a.unique q).1] at b
  have e : gain t (d+1) = 3 * gain t d := by rw [gain,gain,pow_succ']; ring
  rw [mark_eq q,mark_eq r,← gain_balance r.path,← gain_balance q.path,e]
  unfold Increments.diff at m b
  constructor
  · linarith only [mul_le_mul_of_nonneg_right m (survival_bounds z).1]
  linarith only [mul_le_mul_of_nonneg_right b (survival_bounds z).1]

theorem adjacent (p : 0 < n) (c : ℤ) :
    ∀ᶠ i in atTop, 0 < depth n i c ∧ depth n i (c+1) = depth n i c + 1 ∧
      (∃ s, Optimal (depth n i c) s (source n c) (orbit shortcut i n)) ∧
      ∃ t, Optimal (depth n i c+1) t (source n (c+1)) (orbit shortcut i n) := by
  filter_upwards [(odd_tends p).eventually (eventually_gt_atTop c.natAbs),
    (source_spec p c).late,(source_spec p (c+1)).late] with i l a b
  have e : depth n i (c+1) = depth n i c+1 := by unfold depth; omega
  exact ⟨by unfold depth; omega,e,a,e ▸ b⟩

theorem change_bounds (p : 0 < n) (c : ℤ) :
    price n c * bonus (source n c) / 16 ≤ change n c ∧
      change n c ≤ price n (c+1)/3 := by
  obtain ⟨_,l,_,⟨_,a⟩,_,b⟩ := (adjacent p c).exists
  exact two_marks l a b

theorem change_lower (p : 0 < n) (c : ℤ) : -(3/16) * price n c ≤ change n c := by
  have b : -3 ≤ bonus (source n c) := by unfold bonus; split_ifs <;> norm_num
  have m := mul_le_mul_of_nonneg_left b (price_nonneg n c)
  linarith only [m,(change_bounds p c).1]

theorem change_abs (p : 0 < n) (c : ℤ) :
    |change n c| ≤ price n (c+1)/3 + (3/16) * price n c := by
  rw [abs_le]
  have h : 0 ≤ price n c := price_nonneg n c
  have g : 0 ≤ price n (c+1) := price_nonneg n (c+1)
  constructor <;> linarith only [change_lower p c,(change_bounds p c).2,h,g]

end
end ConjectureLab.Collatz.Profiles
