module

public import ConjectureLab.CollatzQueryRemainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform estimate for the weighted inverse recurrence

The induction runs over the odd count. It keeps all mixtures of real
inverse steps and Pascal steps at the same total time or earlier.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

variable {k m j n d y : ℕ} {r : ℝ}

theorem mixed_le (h : Ratio k d r) (small : errorBound k m r ≤ 1)
    (t : j+n ≤ k) (y : ℕ) : mixed j n d y ≤ 2*k.choose d := by
  induction d using Nat.strong_induction_on generalizing j n y with
  | ind d ih =>
    by_cases a : 3 ∣ y
    · rw [mixed_null a]
      positivity
    have z : Lower k d := fun i l _ _ v w => ih i l (h.lower l.le) v w
    have e := z.approx h t m y
    rw [mixed_unit a] at e
    have f := (le_abs_self _).trans (e.trans
      (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _)))
    have g : ((j+n).choose d:ℝ) ≤ k.choose d := by
      exact_mod_cast Nat.choose_le_choose d t
    linarith only [f,g]

theorem mixed_error (h : Ratio k d r) (small : errorBound k m r ≤ 1)
    (u : ¬3 ∣ y) : |mixed k 0 d y - k.choose d| ≤ errorBound k m r*k.choose d := by
  have a : Lower k d := fun _ l _ _ t w => mixed_le (h.lower l.le) small t w
  simpa only [Nat.add_zero,mixed_unit u] using a.approx h (j := k) (n := 0) le_rfl m y

def raw (k d y : ℕ) : ℝ := 2 * 3^d * (size k (d+1) y:ℝ)

theorem raw_zero (d y : ℕ) : raw 0 d y = 0 := by simp [raw,zero_time]

theorem raw_next (k d y : ℕ) :
    raw (k+1) (d+1) y = raw k (d+1) (2*y) + oddRow (raw k d) y := by
  simp only [raw,expand,oddRow]
  split <;> push_cast <;> ring

theorem mixed_next (k d y : ℕ) :
    mixed (k+1) 0 (d+1) y = mixed k 0 (d+1) (2*y) + oddRow (mixed k 0 d) y := by
  rw [mixed,run_first,transfer]
  rfl

/-- The last odd parent may be a multiple of three. Its contribution
differs from the unit normalization by a bounded difference modulo 9. -/
def edge (y : ℕ) : ℝ :=
  match y%9 with
  | 1 | 2 => 0
  | 4 | 8 => 1
  | _ => 2

theorem edge_range (y : ℕ) : 0 ≤ edge y ∧ edge y ≤ 2 := by
  unfold edge
  split <;> norm_num

theorem edge_diff (u : ¬3 ∣ y) :
    (if y%3=2 then (2:ℝ) else 0) - oddRow baseRow y = edge y - edge (2*y) := by
  unfold oddRow baseRow parent edge
  rw [show (2*y)%9 = (2*(y%9))%9 by omega]
  have cases : y%9=1 ∨ y%9=2 ∨ y%9=4 ∨ y%9=5 ∨ y%9=7 ∨ y%9=8 := by omega
  rcases cases with h|h|h|h|h|h <;> rw [h] <;> norm_num <;>
    split_ifs <;> first | omega | norm_num

theorem edge_identity (u : ¬3 ∣ y) (k : ℕ) :
    raw k 0 y - mixed k 0 1 y = edge y - edge (2^k*y) := by
  induction k generalizing y with
  | zero => simp [raw_zero,mixed_unit u]
  | succ k ih =>
    have a : raw (k+1) 0 y = raw k 0 (2*y) + if y%3=2 then 2 else 0 := by
      rw [raw,expand,zero_odd,raw]
      split <;> push_cast <;> ring
    have b : mixed k 0 0 = baseRow := funext (mixed_base k 0)
    rw [a,mixed_next k 0,b,pow_succ,mul_assoc]
    linarith only [ih (show ¬3 ∣ 2*y by omega),edge_diff u]

end
end ConjectureLab.Collatz.Census
