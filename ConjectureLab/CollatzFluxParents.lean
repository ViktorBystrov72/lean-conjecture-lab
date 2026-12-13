module

public import ConjectureLab.CollatzFluxPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sum over all parents of each target

The two possible parents are 2y and, on the class 2 modulo 3,
the odd integer (2y-1)/3. Adding their contributions preserves
any absolutely convergent sum.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

def side (F : ℕ → ℝ) (y : ℕ) : ℝ :=
  if y%3 = 2 then F (2*(y/3)+1) else 0

def incoming (F : ℕ → ℝ) (y : ℕ) : ℝ := F (2*y) + side F y

theorem side_at (F : ℕ → ℝ) (n : ℕ) : side F (3*n+2) = F (2*n+1) := by
  rw [side,ite_eq_left (by omega : (3*n+2)%3 = 2),show (3*n+2)/3 = n by omega]

theorem parents (h : shortcut x = y) :
    x = 2*y ∨ (y%3 = 2 ∧ x = 2*(y/3)+1) := by
  unfold shortcut at h
  split at h <;> omega

theorem from_side (h : y%3 = 2) : shortcut (2*(y/3)+1) = y :=
  (odd_rule _).1.trans (by omega)

theorem incoming_sub (F G : ℕ → ℝ) (y : ℕ) :
    incoming (F-G) y = incoming F y - incoming G y := by
  simp only [incoming,side,Pi.sub_apply]
  split <;> ring

theorem incoming_nonneg (h : 0 ≤ F) (y : ℕ) : 0 ≤ incoming F y := by
  apply add_nonneg (h _)
  unfold side
  split
  · exact h _
  exact le_rfl

theorem incoming_le (h : F ≤ G) (y : ℕ) : incoming F y ≤ incoming G y := by
  have a := incoming_nonneg (sub_nonneg.mpr h) y
  rwa [incoming_sub,sub_nonneg] at a

theorem le_incoming (hf : 0 ≤ F) (h : shortcut x = y) : F x ≤ incoming F y := by
  rcases parents h with e|⟨m,e⟩
  · rw [e,incoming]
    apply le_add_of_nonneg_right
    unfold side
    split
    · exact hf _
    exact le_rfl
  rw [e,incoming,side,ite_eq_left m]
  exact le_add_of_nonneg_left (hf _)

theorem incoming_sum (h : HasSum F α) : HasSum (incoming F) α := by
  have he : Summable (fun n => F (2*n)) :=
    h.summable.comp_injective (i := fun n => 2*n) (by intro i j; dsimp; omega)
  have ho : Summable (fun n => F (2*n+1)) :=
    h.summable.comp_injective (i := fun n => 2*n+1) (by intro i j; dsimp; omega)
  have inj : Function.Injective (fun i : ℕ => 3*i+2) := by intro i j; dsimp; omega
  have outside (n : ℕ) (a : n ∉ Set.range (fun i : ℕ => 3*i+2)) : side F n = 0 := by
    exact ite_eq_right (fun e : n%3 = 2 => a ⟨n/3, by dsimp; omega⟩)
  have hs : HasSum (side F) (∑' n, F (2*n+1)) := by
    apply (inj.hasSum_iff outside).mp
    exact ho.hasSum.congr_fun (side_at F)
  rw [← h.tsum_eq,← tsum_even_add_odd he ho]
  exact he.hasSum.add hs

end
end Flux
end ConjectureLab.Collatz
