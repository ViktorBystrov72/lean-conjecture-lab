module

public import ConjectureLab.CollatzRouteBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving mass down a tree of frequencies
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

/-- The squared modulus of a normalized Fourier factor. -/
structure Kernel where
  value : ℕ → ℕ → ℝ
  low (n x : ℕ) : 0 ≤ value n x
  high (n x : ℕ) : value n x ≤ 1
  conserve {b n : ℕ} (l : b < n) (c : Bool) (f : ℕ → ℝ) :
    ∑ x ∈ active b n, value n x * f (parent n x c) = ∑ y ∈ active b (n-1), f y

namespace Kernel
variable (K : Kernel)

def path (n x : ℕ) : List Bool → ℝ
  | [] => 1
  | c :: w => K.value n x * path (n-1) (parent n x c) w

theorem bounds (n x : ℕ) (w : List Bool) : 0 ≤ K.path n x w ∧ K.path n x w ≤ 1 := by
  induction w generalizing n x with
  | nil => simp [path]
  | cons c w ih =>
    rw [path]
    have h := ih (n-1) (parent n x c)
    exact ⟨mul_nonneg (K.low _ _) h.1,(mul_le_of_le_one_right (K.low _ _) h.2).trans
      (K.high _ _)⟩

theorem path_append (n x : ℕ) (w v : List Bool) :
    K.path n x (w++v) = K.path n x w * K.path (n-w.length) (ancestor n x w) v := by
  induction w generalizing n x with
  | nil => simp [path,ancestor]
  | cons c w ih =>
    rw [List.cons_append,path,ih,path,mul_assoc,List.length_cons,ancestor,
      show n-(w.length+1)=n-1-w.length by omega]

theorem forward (l : b+w.length ≤ n) (f : ℕ → ℝ) :
    (∑ x ∈ active b n, K.path n x w * f (ancestor n x w)) =
      ∑ y ∈ active b (n-w.length), f y := by
  induction w generalizing n with
  | nil => simp [path,ancestor]
  | cons c w ih =>
    rw [List.length_cons] at l
    have q := K.conserve (b := b) (n := n) (by omega) c
      (fun y => K.path (n-1) y w * f (ancestor (n-1) y w))
    simp only [path,ancestor,mul_assoc,List.length_cons]
    rw [q,ih (by omega),show n-1-w.length=n-(w.length+1) by omega]

def transfer (m : ℕ) (f : ℕ → ℝ) (x : ℕ) :=
  𝔼 w ∈ flips m, K.path (2*m) x w * f (ancestor (2*m) x w)

theorem transfer_sum (l : b ≤ m) (f : ℕ → ℝ) :
    ∑ x ∈ active b (2*m), K.transfer m f x = ∑ y ∈ active b m, f y := by
  rw [← expect_const (has_flips m) (∑ y ∈ active b m, f y)]
  unfold transfer
  rw [← expect_sum_comm]
  apply expect_congr rfl
  intro w hw
  have q := mem_flips.mp hw
  rw [K.forward (by omega),show 2*m-w.length = m by omega]

theorem transfer_pos (l : b ≤ m) {f : ℕ → ℝ} (pos : ∀ y ∈ active b m, 0 ≤ f y)
    (h : x ∈ active b (2*m)) : 0 ≤ K.transfer m f x := by
  apply expect_nonneg
  intro w hw
  have q := mem_flips.mp hw
  have a := ancestor_active (w := w) (by omega) h
  rw [show 2*m-w.length = m by omega] at a
  exact mul_nonneg (K.bounds _ _ _).1 (pos _ a)

end Kernel

end
end ConjectureLab.Collatz.Route
