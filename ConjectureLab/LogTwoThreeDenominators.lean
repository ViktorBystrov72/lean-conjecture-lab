module

public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A denominator for simultaneous logarithmic approximation

Build a common multiple of the integers from 1 to m of size at most
4^m. Pascal's identity lets the central binomial coefficient supply
all new divisibilities when the interval is doubled.
-/

@[expose] public section
namespace ConjectureLab
namespace LogTwoThree

/-- Exactly the divisibilities used to integrate nonconstant terms. -/
def Clears (D m : ℕ) : Prop := ∀ k : ℕ, 0 < k → k ≤ m → k ∣ D

private theorem Clears.step {D h : ℕ} (clr : Clears D h) (k : ℕ) (pos : 0 < k)
    (r l : ℕ) (lo : r < l) (hi : l ≤ h) : k ∣ D * (k+r).choose l := by
  induction r generalizing l with
  | zero =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    obtain ⟨d, eq⟩ := clr (j+1) (by omega) hi
    rw [Nat.add_zero, eq]
    refine ⟨n.choose j * d, ?_⟩
    rw [← mul_assoc (n+1) (n.choose j), Nat.add_one_mul_choose_eq]
    ring
  | succ r ih =>
    cases l with
    | zero => omega
    | succ j =>
      rw [← Nat.add_assoc, Nat.choose_succ_succ', Nat.mul_add]
      exact dvd_add (ih j (by omega) (by omega)) (ih (j+1) (by omega) hi)

theorem denominator (m : ℕ) : ∃ D : ℕ, 0 < D ∧ D ≤ 4^m ∧ Clears D m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases small : m ≤ 1
    · refine ⟨1, by decide, Nat.one_le_pow _ _ (by decide), fun k hp hk => ?_⟩
      rw [show k = 1 by omega]
    let l := m / 2
    let h := m - l
    have hl : l ≤ h := by unfold h l; omega
    have hm : h < m := by unfold h l; omega
    have sum : h + l = m := by unfold h l; omega
    obtain ⟨D, dp, db, clr⟩ := ih h hm
    refine ⟨D * m.choose l, Nat.mul_pos dp (Nat.choose_pos (by omega)), ?_, ?_⟩
    · have cm : m.choose l ≤ 2^(m-1) := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ m)] using Nat.choose_succ_le_two_pow (m-1) l
      apply (Nat.mul_le_mul db cm).trans
      rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold h l
      omega
    · intro k kp km
      by_cases le : k ≤ h
      · exact dvd_mul_of_dvd_left (clr k kp le) _
      have d := clr.step k kp (m-k) l (by omega) hl
      rwa [Nat.add_sub_of_le km] at d

end LogTwoThree
end ConjectureLab
