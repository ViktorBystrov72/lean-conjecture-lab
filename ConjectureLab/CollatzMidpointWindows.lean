module

public import ConjectureLab.CollatzMidpointRuns
public import ConjectureLab.CollatzProgressionDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Arbitrarily long optimal prefixes on the component of one

Any fixed limits on the central time and the extra odd count
admit arbitrarily large starts that still reach one. The factor
two thirds is attained already at the first odd step.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

def Window (n L v : ℕ) : Prop :=
  ∀ ⦃t u y i j x⦄, t ≤ L → Path t u n y → Path i j x y → j ≤ u+v →
    (t ≠ i ∨ u ≠ j) → gain i j ≤ (2/3)*gain t u

theorem window (run : 2^l ∣ n+1) (tri : 3^v ∣ n) : Window n l v := by
  intro t u y i j x lt a b c e
  have r := (Nat.pow_dvd_pow 2 lt).trans run
  have ft := (oddSteps_run r).symm.trans a.2
  subst u
  have w := (gain_pos t t)
  have k := oddSteps_le i x
  rw [b.2] at k
  rcases lt_trichotomy j t with f|f|f
  · exact fewer_loss f k
  · subst j
    linarith only [same_loss (show t < i by omega),w]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le f.le
  have dv := (Nat.pow_dvd_pow 3 (by omega : s ≤ v)).trans tri
  rw [← a.1] at b
  linarith only [extra_loss r dv (by omega) b,w]

theorem tight (m : ¬2 ∣ n) {r : ℝ} (h : Dominant n r) : 2/3 ≤ r := by
  have a : Path 1 1 n (shortcut n) :=
    ⟨rfl,by simp [oddSteps,show n%2 ≠ 0 by omega]⟩
  have b : Path 0 0 (shortcut n) (shortcut n) := ⟨rfl,rfl⟩
  have c := h a b (by omega)
  norm_num [gain] at c
  linarith

theorem terminating_residue (l v B : ℕ) :
    ∃ n, B < n ∧ ReachesOne step n ∧ 2^l ∣ n+1 ∧ 3^v ∣ n := by
  obtain ⟨r,_,a,b⟩ := odd_run_residue l v
  obtain ⟨n,hn,f,g⟩ := Progressions.reaches_in_class (by positivity : 0 < 2^l*3^v) r B
  exact ⟨n,hn,g,((f.add_right 1).dvd_iff (dvd_mul_right _ _)).mpr a,
    (f.dvd_iff (dvd_mul_left _ _)).mpr b⟩

theorem terminating_window (l v B : ℕ) :
    ∃ n, B < n ∧ ReachesOne step n ∧ Window n l v := by
  obtain ⟨n,h,f,a,b⟩ := terminating_residue l v B
  exact ⟨n,h,f,window a b⟩

theorem odd_endpoint (run : 2^(d+1) ∣ n+1) : Read d n d (orbit shortcut d n) := by
  have a := (Nat.pow_dvd_pow 2 (by omega : d ≤ d+1)).trans run
  have b := oddSteps_run a
  have c := oddSteps_run run
  rw [oddSteps_add,b] at c
  refine ⟨image_of_path (show Path d d n (orbit shortcut d n) from ⟨rfl,b⟩),?_⟩
  intro f
  have k := Nat.mod_eq_zero_of_dvd f
  simp [oddSteps,k] at c

end
end Midpoints
end ConjectureLab.Collatz
