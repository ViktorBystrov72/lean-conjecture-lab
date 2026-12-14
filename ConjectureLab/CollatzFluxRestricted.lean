module

public import ConjectureLab.CollatzFluxDeficit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Restriction to an arbitrary finite set of vertices

Stop a path as soon as it leaves the prescribed set. The
iteration for this problem uses no information from outside
the set beyond its outgoing edges.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

variable {C : Finset ℕ}

def confined (A : Finset ℕ) : ℕ → ℕ → ℝ
  | 0 => 0
  | k+1 => fun y => if y ∈ A then update (confined A k) y else 0

def Supported (A : Finset ℕ) (F : ℕ → ℝ) : Prop := ∀ x ∉ A, F x = 0

def Within (A : Finset ℕ) (x t : ℕ) : Prop := 0 < x ∧ ∀ i ≤ t, orbit shortcut i x ∈ A

theorem Within.prefix (h : Within A x t) (a : i ≤ t) : Within A x i :=
  ⟨h.1,fun _ l => h.2 _ (l.trans a)⟩

theorem Within.next (h : Within A x t) (a : orbit shortcut (t+1) x ∈ A) :
    Within A x (t+1) := by
  refine ⟨h.1,fun i l => ?_⟩
  rcases eq_or_lt_of_le l with rfl|b
  · exact a
  exact h.2 i (by omega)

theorem confined_at (h : y ∈ A) (k : ℕ) :
    confined A (k+1) y = update (confined A k) y := by simp only [confined,h,↓reduceIte]

theorem confined_support (A : Finset ℕ) (k : ℕ) : Supported A (confined A k) := by
  intro x a
  cases k with
  | zero => rfl
  | succ k => simp only [confined,a,↓reduceIte]

theorem confined_nonneg (A : Finset ℕ) (k : ℕ) : 0 ≤ confined A k := by
  intro y
  by_cases h : y ∈ A
  · cases k with
    | zero => exact le_rfl
    | succ k => rw [confined_at h]; exact (supply_nonneg _).trans (update_supply _ _)
  exact (confined_support A k y h).ge

theorem confined_mono (m : A ⊆ C) (a : i ≤ j) : confined A i ≤ confined C j := by
  induction i generalizing j with
  | zero => exact confined_nonneg _ _
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      intro y
      by_cases h : y ∈ A
      · rw [confined_at h,confined_at (m h)]
        exact update_mono (ih (by omega : i ≤ j)) y
      rw [confined_support A _ y h]
      exact confined_nonneg _ _ y

theorem confined_le (A : Finset ℕ) (k : ℕ) : confined A k ≤ full := by
  induction k with
  | zero => exact full_nonneg
  | succ k ih =>
    intro y
    by_cases h : y ∈ A
    · rw [confined_at h]
      exact (update_mono ih y).trans_eq (congrFun stationary y)
    rw [confined_support A _ y h]
    exact full_nonneg y

theorem confined_allowed (h : Within A x t) (l : t < n) :
    carried t x ≤ confined A n (orbit shortcut t x) := by
  induction t generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [confined_at (h.2 _ le_rfl),carried_start]
      exact update_supply _ _
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [confined_at (h.2 _ le_rfl),carried_next h.1,shortcut_orbit_add]
      exact (mul_le_mul_of_nonneg_left (ih (h.prefix (Nat.le_succ _)) (by omega : t < n))
        (discount_nonneg _)).trans (update_parent _ rfl)

end
end Flux
end ConjectureLab.Collatz
