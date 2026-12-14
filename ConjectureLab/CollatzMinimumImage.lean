module

public import ConjectureLab.CollatzLinearScanDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The least restored image at each odd depth

The minimum can be certified by a bounded calculation. Its odd part
is a target reached by a path with the corresponding odd count.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def bottom (d : ℕ) := sInf (Set.range fun i => orbit grow d (i+1))

theorem bottom_le (px : 0 < x) (d : ℕ) : bottom d ≤ orbit grow d x := by
  apply Nat.sInf_le
  exact ⟨x-1,by simp only [Nat.sub_add_cancel (show 1 ≤ x from px)]⟩

theorem attained (d : ℕ) : ∃ x, 0 < x ∧ orbit grow d x = bottom d := by
  obtain ⟨i,e⟩ := Nat.sInf_mem (Set.range_nonempty fun i => orbit grow d (i+1))
  exact ⟨_,Nat.succ_pos i,e⟩

theorem bottom_pos (d : ℕ) : 0 < bottom d := by
  obtain ⟨x,p,e⟩ := attained d
  rw [← e]
  exact positive p d

theorem bottom_zero : bottom 0 = 1 :=
  Nat.le_antisymm (bottom_le (by decide : 0 < 1) 0) (bottom_pos _)

/-- The inequality at the cutoff excludes every larger source as well. -/
theorem bottom_check (p : 0 < x) (stop : orbit grow d x ≤ 3^d*N)
    (h : ∀ i < N, 0 < i → orbit grow d x ≤ orbit grow d i) :
    bottom d = orbit grow d x := by
  apply (bottom_le p d).antisymm
  obtain ⟨i,b,e⟩ := attained d
  rw [← e]
  rcases lt_or_ge i N with l|l
  · exact h i l b
  exact stop.trans ((Nat.mul_le_mul_left _ l).trans (grow_lower i d))

theorem bottom_next (d : ℕ) : 3 * bottom d < bottom (d+1) := by
  obtain ⟨x,p,e⟩ := attained (d+1)
  rw [← e,grow_add d 1]
  change _ < grow _
  rw [grow,ite_eq_right (positive p d).ne']
  exact (Nat.mul_le_mul_left 3 (bottom_le p d)).trans_lt
    (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))

theorem bottom_grow (d : ℕ) : bottom (d+1) ≤ grow (bottom d) := by
  obtain ⟨x,p,e⟩ := attained d
  rw [← e]
  have l := bottom_le p (d+1)
  rw [grow_add d 1] at l
  exact l

theorem decompose (d : ℕ) : ∃ t y, ¬2 ∣ y ∧ bottom d = 2^t*y :=
  Nat.exists_eq_pow_mul_and_not_dvd (bottom_pos d).ne' 2 (by decide)

def time (d : ℕ) := (decompose d).choose
def target (d : ℕ) := (decompose d).choose_spec.choose

theorem target_odd (d : ℕ) : ¬2 ∣ target d := (decompose d).choose_spec.choose_spec.1

theorem bottom_eq (d : ℕ) : bottom d = 2^time d * target d :=
  (decompose d).choose_spec.choose_spec.2

theorem target_pos (d : ℕ) : 0 < target d := by have := target_odd d; omega

theorem target_read (e : orbit grow d x = bottom d) : Read d x (time d) (target d) :=
  ⟨e.trans (bottom_eq d),target_odd d⟩

theorem target_zero : target 0 = 1 := by
  have e := bottom_eq 0
  rw [bottom_zero] at e
  exact (Nat.le_mul_of_pos_left (target 0) (Nat.two_pow_pos (time 0))).trans_eq e.symm
    |>.antisymm (target_pos 0)

theorem target_unit (d : ℕ) : ¬3 ∣ target d := by
  rcases Nat.eq_zero_or_pos d with rfl|p
  · rw [target_zero]; decide
  obtain ⟨x,b,e⟩ := attained d
  exact (target_read e).unit b p

theorem target_path (px : 0 < x) (e : orbit grow d x = bottom d) :
    Path (time d) d x (target d) :=
  Frontier.path_to_odd px (e.trans (bottom_eq d)) (target_odd d)

theorem time_ge (d : ℕ) : d ≤ time d := by
  obtain ⟨x,p,e⟩ := attained d
  exact (target_path p e).2.ge.trans (oddSteps_le _ _)

end
end Minima
end ConjectureLab.Collatz
