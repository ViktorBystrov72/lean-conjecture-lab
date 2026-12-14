module

public import ConjectureLab.CollatzSeparationRepeat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Mixed prefixes of a binary path

Dropping a binary digit has the same effect as following the chosen
edge and then dropping a ternary digit for each rise. Thus on a path
without proper ternary prefix relations the only mixed prefixes at
other vertices are strings of actual binary deletions.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {X : ℕ → ℕ} {i j a b x y : ℕ}

def Clear (X : ℕ → ℕ) : Prop :=
  ∀ i j b, 0 < b → X i / 3^b ≠ X j

def Deletes (X : ℕ → ℕ) (i a : ℕ) : Prop :=
  ∀ t < a, X (i+t+1) = X (i+t)/2

theorem drop_one (h : Allowed x y) : y / 3^rise x y = x/2 := by
  unfold rise
  split
  · simp_all only [pow_zero,Nat.div_one]
  · rcases h with e | ⟨_,e⟩
    · contradiction
    rw [pow_one]
    omega

theorem erase (step : ∀ i, Allowed (X i) (X (i+1))) (i a : ℕ) :
    ∃ d, X i / 2^a = X (i+a) / 3^d ∧ (d = 0 → Deletes X i a) := by
  induction a with
  | zero => exact ⟨0,by simp,fun _ _ lt => by omega⟩
  | succ a ih =>
    obtain ⟨d,h,drop⟩ := ih
    let r := rise (X (i+a)) (X (i+a+1))
    refine ⟨r+d,?_,?_⟩
    · rw [pow_succ,← Nat.div_div_eq_div_mul,h,Nat.div_div_eq_div_mul,
        Nat.mul_comm (3^d),← Nat.div_div_eq_div_mul,← drop_one (step (i+a)),Nat.div_div_eq_div_mul,
        ← pow_add,← Nat.add_assoc i a]
    · intro zero t ht
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ ht) with lt | rfl
      · exact drop (by omega) t lt
      · have e : r = 0 := by omega
        unfold r rise at e
        split at e <;> simp_all

theorem Deletes.value (h : Deletes X i a) : X (i+a) = X i / 2^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← Nat.add_assoc,h a (by omega),ih (fun t ht => h t (by omega)),
      Nat.div_div_eq_div_mul,pow_succ]

theorem Clear.mixed (f : Clear X) (step : ∀ i, Allowed (X i) (X (i+1))) :
    X i / (2^a*3^b) = X j ↔ b = 0 ∧ Deletes X i a ∧ X (i+a) = X j := by
  constructor
  · intro eq
    obtain ⟨d,h,drop⟩ := erase step i a
    rw [← Nat.div_div_eq_div_mul,h,Nat.div_div_eq_div_mul,← pow_add] at eq
    have e : d+b = 0 := Nat.eq_zero_of_not_pos (fun lt => f _ _ _ lt eq)
    have hd := drop (by omega)
    rw [e,pow_zero,Nat.div_one] at eq
    exact ⟨by omega,hd,eq⟩
  · rintro ⟨rfl,hd,e⟩
    rw [pow_zero,Nat.mul_one,← hd.value,e]

end
end Separation
end ConjectureLab.Collatz
