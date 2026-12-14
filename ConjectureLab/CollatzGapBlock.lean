module

public import ConjectureLab.CollatzGapSilence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# At least A odd inputs in each block of length 4 A n
-/

@[expose] public section
namespace ConjectureLab.Collatz.SparseGap

open Sparse Filter Finset

noncomputable section

open Partners Coalescence

variable {A d n i x y t b : ℕ}

def block (A n : ℕ) := 4*A*n

def cut (A n j : ℕ) := 2*A*n+2*n*j

theorem cut_mono {j k : ℕ} (l : j ≤ k) : cut A n j ≤ cut A n k :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _

theorem cut_top (A n : ℕ) : cut A n A = block A n := by
  unfold cut block
  ring

theorem cut_succ (A n j : ℕ) : cut A n (j+1) = cut A n j + 2*n := by
  unfold cut
  ring

theorem spend_block (g : NoGap A n) (e : d ≤ A*n)
    (a : distance d i x y ≤ 3^d) (u : oddSteps (i+block A n) x ≤ d)
    (v : oddSteps (i+block A n) y ≤ d) (h : ¬Meet (i+block A n) x y) :
    mass i x y + A ≤ mass (i+block A n) x y := by
  by_contra! bad
  have step : ∀ j ≤ A, mass i x y + j ≤ mass (i+cut A n j) x y := by
    intro j l
    induction j with
    | zero => exact mono (Nat.le_add_right _ _) _ _
    | succ j ih =>
      have w : cut A n j ≤ block A n := (cut_mono (by omega : j ≤ A)).trans_eq (cut_top A n)
      have z := (cut_mono (A := A) (n := n) l).trans_eq (cut_top A n)
      rw [cut_succ] at z
      have f : i+cut A n j+2*n ≤ i+block A n := by omega
      have m := mono (Nat.add_le_add_left w i) x y
      have r := spend_one g (Nat.le_add_right _ _) w e a
        ((oddSteps_mono f _).trans u) ((oddSteps_mono f _).trans v) (earlier h f) (m.trans bad.le)
      rw [cut_succ,← add_assoc i]
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt r)
  have r := step A le_rfl
  rw [cut_top] at r
  exact bad.not_ge r

theorem many_blocks (g : NoGap A n) (e : d ≤ A*n)
    (a : distance d b x y ≤ 3^d) (u : oddSteps t x ≤ d)
    (v : oddSteps t y ≤ d) (h : ¬Meet t x y) :
    ∀ j, b+block A n*j ≤ t → mass b x y + A*j ≤ mass (b+block A n*j) x y := by
  intro j l
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← add_assoc] at l
    have c : b+block A n*j ≤ t := by omega
    have z := stays_short ((oddSteps_mono c _).trans u) ((oddSteps_mono c _).trans v)
      (Nat.le_add_right b _) a
    have w := spend_block g e z ((oddSteps_mono l _).trans u)
      ((oddSteps_mono l _).trans v) (earlier h l)
    rw [Nat.mul_succ,Nat.mul_succ,← add_assoc,← add_assoc b]
    exact (Nat.add_le_add_right (ih c) _).trans w

end
end ConjectureLab.Collatz.SparseGap
