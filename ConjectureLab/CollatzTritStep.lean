module

public import ConjectureLab.CollatzRoundDecoder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-step rules for the first ternary digit
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

/-- The largest ternary place of a positive integer. -/
def place (x : ℕ) := 3^Nat.log 3 x

/-- One for a leading two, zero for a leading one. -/
def bit (x : ℕ) := if 2*place x ≤ x then 1 else 0

theorem place_bounds (p : 0 < x) : place x ≤ x ∧ x < 3*place x := by
  rw [place,← pow_succ']
  exact ⟨Nat.pow_log_le_self 3 p.ne',Nat.lt_pow_succ_log_self (by decide) x⟩

theorem bit_cases (x : ℕ) : bit x = 0 ∨ bit x = 1 := by
  rw [bit]
  split <;> simp

theorem two_iff : bit x = 1 ↔ 2*place x ≤ x := by
  rw [bit]
  split <;> simp_all

theorem one_iff : bit x = 0 ↔ x < 2*place x := by
  rw [bit]
  split <;> simp_all

theorem from_two (p : 0 < x) (b : bit x = 1) :
    bit (shortcut x) = 0 ∧
    ((x % 2 = 0 ∧ 2*shortcut x = x ∧ Nat.log 3 (shortcut x) = Nat.log 3 x) ∨
     (x % 2 = 1 ∧ 2*shortcut x = 3*x+1 ∧ Nat.log 3 (shortcut x) = Nat.log 3 x+1)) := by
  have a := (place_bounds p).2
  have u := two_iff.mp b
  have v : 0 < place x := by unfold place; positivity
  by_cases e : x%2 = 0
  · have l : 2*shortcut x = x := by rw [shortcut,ite_eq_left e]; omega
    have h : Nat.log 3 (shortcut x) = Nat.log 3 x :=
      Nat.log_eq_of_pow_le_of_lt_pow (show place x ≤ shortcut x by omega)
        (by rw [pow_succ']; change shortcut x < 3*place x; omega)
    refine ⟨one_iff.mpr ?_,Or.inl ⟨e,l,h⟩⟩
    rw [place,h]
    change shortcut x < 2*place x
    omega
  have l : 2*shortcut x = 3*x+1 := by rw [shortcut,ite_eq_right e]; omega
  have h : Nat.log 3 (shortcut x) = Nat.log 3 x+1 :=
    Nat.log_eq_of_pow_le_of_lt_pow
      (by rw [pow_succ']; change 3*place x ≤ shortcut x; omega)
      (by rw [pow_succ',pow_succ']; change shortcut x < 3*(3*place x); omega)
  refine ⟨one_iff.mpr ?_,Or.inr ⟨by omega,l,h⟩⟩
  rw [place,h,pow_succ']
  change shortcut x < 2*(3*place x)
  omega

theorem from_one (p : 0 < x) (b : bit x = 0) :
    (x % 2 = 0 ∧ 2*shortcut x = x ∧ Nat.log 3 x = Nat.log 3 (shortcut x)+1) ∨
    (x % 2 = 1 ∧ 2*shortcut x = 3*x+1 ∧ Nat.log 3 (shortcut x) = Nat.log 3 x) := by
  have a := (place_bounds p).1
  have u := one_iff.mp b
  by_cases e : x%2 = 0
  · have l : 2*shortcut x = x := by rw [shortcut,ite_eq_left e]; omega
    obtain ⟨j,h⟩ : ∃ j, Nat.log 3 x = j+1 := by
      cases h : Nat.log 3 x with
      | zero => rw [place,h,pow_zero] at u; omega
      | succ j => exact ⟨j,rfl⟩
    rw [place,h,pow_succ'] at a u
    left
    refine ⟨e,l,?_⟩
    have g : Nat.log 3 (shortcut x) = j :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ']; omega)
    omega
  have l : 2*shortcut x = 3*x+1 := by rw [shortcut,ite_eq_right e]; omega
  right
  refine ⟨by omega,l,?_⟩
  exact Nat.log_eq_of_pow_le_of_lt_pow (show place x ≤ shortcut x by omega)
    (by rw [pow_succ']; change shortcut x < 3*place x; omega)

theorem rank_step (p : 0 < x) :
    Nat.log 3 (shortcut x)+1 = Nat.log 3 x + bit x + x%2 := by
  rcases bit_cases x with b|b
  · rcases from_one p b with ⟨e,_,h⟩|⟨e,_,h⟩ <;> omega
  rcases (from_two p b).2 with ⟨e,_,h⟩|⟨e,_,h⟩ <;> omega

end
end ConjectureLab.Collatz.LeadTrit
