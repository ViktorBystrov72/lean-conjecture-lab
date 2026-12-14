module

public import ConjectureLab.CollatzDelayWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A chain of first hitting times in one binary residue class
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def date (k i : ℕ) := k+offset i+(i+2)

theorem date_zero : date k 0 = k+6 := by unfold date; rw [offset_zero]

theorem date_step (k i : ℕ) :
    date k i + 2 ≤ date k (i+1) ∧ date k (i+1) ≤ date k i + 3 := by
  unfold date
  have := offset_step i
  omega

theorem date_bounds (k i : ℕ) :
    k+6+2*i ≤ date k i ∧ date k i ≤ k+6+3*i := by
  unfold date
  have := offset_bounds i
  omega

theorem date_strict (k : ℕ) : StrictMono (date k) :=
  strictMono_nat_of_lt_succ fun i => by have := date_step k i; omega

theorem realize (ps : 0 < s) (l : s+3*i+4 ≤ k) :
    ∃ x, Cell k s x ∧ Clock x (k+offset i) (i+2) :=
  (fit (offset_seed i) l).place ps

theorem Cell.same (w : Cell k s x) (v : Cell k s y) :
    x ≡ y [MOD 2^s] := by
  have e := (Nat.modEq_zero_iff_dvd.mpr w.digits).trans
    (Nat.modEq_zero_iff_dvd.mpr v.digits).symm
  exact Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime (2^s) 3 by
    simpa using (Routing.pow32 1 s).symm) (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) e)

theorem Cell.count (w : Cell k s x) (p : 0 < a) (l : a ≤ s) :
    oddSteps a x = 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨q,e⟩ := (Nat.pow_dvd_pow 2 l).trans w.digits
  rw [Nat.pow_succ',mul_assoc] at e
  have o : x%2 ≠ 0 := by omega
  have z : shortcut x = 2^j*q := by simp only [shortcut,o,↓reduceIte]; omega
  simp only [oddSteps,z,o,↓reduceIte,(halves j q).2]

theorem cell_chain (ps : 0 < s) (l : s+3*m+4 ≤ k) :
    ∃ f : ℕ → ℕ, (∀ i ≤ m, Cell k s (f i) ∧
      (orbit step (date k i) (f i) = 1 ∧ AboveUntil (date k i) (f i) 1)) ∧
      (∀ i ≤ m, ∀ j ≤ m, f i ≡ f j [MOD 2^s]) ∧
      (∀ i ≤ m, ∀ j ≤ m, f i = f j → i = j) := by
  have e (i : ℕ) : ∃ x, Cell k s x ∧ Clock x (k+offset (min i m)) (min i m+2) :=
    realize ps (by omega)
  choose f hf using e
  have h (i : ℕ) (u : i ≤ m) : Cell k s (f i) ∧ Clock (f i) (k+offset i) (i+2) :=
    by simpa only [min_eq_left u] using hf i
  refine ⟨f,fun i u => ⟨(h i u).1,(h i u).2.first.2⟩,
    fun i u j v => (h i u).1.same (h j v).1,?_⟩
  intro i u j v eq
  have b := (h i u).2
  rw [eq] at b
  have := (b.unique (h j v).2).2
  omega

end
end Delays
end ConjectureLab.Collatz
