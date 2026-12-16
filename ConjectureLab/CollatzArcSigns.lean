module

public import ConjectureLab.CollatzArcBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A gap around all translates of a signed grid frequency

The single central frequency is positive. The reflected copy and
every nontrivial translate are excluded using the odd count twice.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Arc

open Delays

variable {x k h t d M : ℕ} {a l : ℤ}

theorem abs_gap (a b : ℤ) :
    gap a.natAbs b.natAbs ≤ (a-b).natAbs := by
  unfold gap
  omega

private theorem multiple (h : ℕ) (l : ℤ) :
    ((2:ℤ)^h*l).natAbs = 2^h*l.natAbs := by
  rw [Int.natAbs_mul,Int.natAbs_pow]
  rfl

private theorem no_alias (p : 0 < x) (b : 2*4^M*x < 2^h)
    (r : l ≠ 0) (c : Clock ((x:ℤ)+2^h*l).natAbs t d) (u : d ≤ M) : False := by
  have ll : 0 < l.natAbs := by omega
  have m : x < ((2:ℤ)^h*l).natAbs := by
    rw [multiple]
    exact ((Nat.le_mul_of_pos_left x (show 0 < 2*4^M by positivity)).trans_lt b).trans_le
      (Nat.le_mul_of_pos_right _ ll)
  have ne : ((x:ℤ)+2^h*l).natAbs ≠ 2^h*l.natAbs := by
    rw [← multiple]
    omega
  have g : gap ((x:ℤ)+2^h*l).natAbs (2^h*l.natAbs) = x := by
    rw [← multiple]
    unfold gap
    omega
  have z := off_center ll c ne
  rw [g] at z
  exact b.not_ge (z.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u))))

/-- Bound from below the distance to each translate of the target.
Both signs of the spectrum are covered. -/
theorem signed_gap (p : 0 < x) (b : 2*4^M*x < 2^h)
    (c : Clock a.natAbs t d) (u : d ≤ M) (ne : a ≠ (2:ℤ)^k*x) (l : ℤ) :
    2^k ≤ 2*4^M*(a - (2:ℤ)^k*(x + 2^h*l)).natAbs := by
  let v := (x:ℤ)+2^h*l
  have vp : 0 < v.natAbs := by
    by_cases z : l = 0
    · simpa [v,z] using p
    have e : x < ((2:ℤ)^h*l).natAbs := by
      rw [multiple]
      exact ((Nat.le_mul_of_pos_left x (show 0 < 2*4^M by positivity)).trans_lt b).trans_le
        (Nat.le_mul_of_pos_right _ (show 0 < l.natAbs by omega))
    unfold v
    omega
  change 2^k ≤ 2*4^M*(a - (2:ℤ)^k*v).natAbs
  by_cases eq : a.natAbs = 2^k*v.natAbs
  · rw [eq] at c
    obtain ⟨j,f,_⟩ := (centered vp).mp c
    have l0 : l = 0 := by
      by_contra z
      exact no_alias p b z f u
    have ve : v = (x:ℤ) := by simp [v,l0]
    rw [ve] at eq ⊢
    have e : 2^k ≤ ((2:ℤ)^k*x).natAbs := by
      rw [multiple,Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right _ p
    have same : a.natAbs = ((2:ℤ)^k*x).natAbs := by
      rw [multiple,Int.natAbs_natCast]
      exact eq
    have r : 2^k ≤ (a-(2:ℤ)^k*x).natAbs := by
      apply e.trans
      generalize (2:ℤ)^k*x = z at ne same ⊢
      omega
    exact r.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have r := off_center vp c eq
  have g := abs_gap a ((2:ℤ)^k*v)
  rw [multiple] at g
  exact r.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) u)) g)

end ConjectureLab.Collatz.Arc
