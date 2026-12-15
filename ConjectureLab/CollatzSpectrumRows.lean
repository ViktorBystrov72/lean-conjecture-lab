module

public import ConjectureLab.CollatzQueryFormula
public import ConjectureLab.CollatzQueryBinomial
public import ConjectureLab.CollatzRoundSquare
public import ConjectureLab.CollatzMidpointFactors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating synchronized starts by the odd count before a binary cut
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}

/-- Synchronized starts below the strict cutoff B after normalization. -/
def pool (n B k : ℕ) : Finset ℕ :=
  (range (B*2^k)).filter fun y => Same (2^k*n) y

/-- The finite test uses exactly D applications of the restored map. -/
def checked (n B k D : ℕ) : Finset ℕ :=
  (range (B*2^k)).filter fun y => orbit grow D (2^k*n) = orbit grow D y

def count (n B k : ℕ) := (checked n B k k).card

/-- Allowed endpoints after the k shortcut steps. The test on w has
no dependence on k. At depth zero no unit restriction is needed. -/
def row (n B j : ℕ) : Finset ℕ :=
  (range (B*3^j)).filter fun w => Same (orbit grow j n) w ∧ (0 < j → ¬3 ∣ w)

def Bound (n B D : ℕ) : Prop := ∀ ⦃j w⦄, w ∈ row n B j → j ≤ D

def Below (n B : ℕ) : Prop := ∃ j, B*3^j < orbit grow j n

theorem mem_pool : y ∈ pool n B k ↔ y < B*2^k ∧ Same (2^k*n) y := by
  simp only [pool, mem_filter, mem_range]

theorem mem_checked : y ∈ checked n B k D ↔
    y < B*2^k ∧ orbit grow D (2^k*n) = orbit grow D y := by
  simp only [checked, mem_filter, mem_range]

theorem checked_sub (n B k D : ℕ) : checked n B k D ⊆ pool n B k :=
  fun _ h => mem_pool.mpr ⟨(mem_checked.mp h).1, D, (mem_checked.mp h).2⟩

theorem mem_row : w ∈ row n B j ↔
    w < B*3^j ∧ Same (orbit grow j n) w ∧ (0 < j → ¬3 ∣ w) := by
  simp only [row, mem_filter, mem_range]

theorem cut_iff (p : Path k j y w) :
    y ∈ pool n B k ↔ w ∈ row n B j := by
  have split := (shortcut_digit_split k y).2.2
  rw [p.1,p.2] at split
  have c : y < B*2^k ↔ w < B*3^j := by
    rw [← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k),split,
      Nat.div_lt_iff_lt_mul (by positivity)]
  have s : Same (2^k*n) y ↔ Same (orbit grow j n) w := by
    rw [← same_iterate j,grow_scale,image_of_path p,same_scale]
  have u : 0 < j → ¬3 ∣ w := by
    rw [← p.1,← p.2]
    exact unit_target
  rw [mem_pool,mem_row,c,s,and_iff_left u]

theorem at_cut (a : y ∈ pool n B k) :
    orbit shortcut k y ∈ row n B (oddSteps k y) :=
  (cut_iff ⟨rfl,rfl⟩).mp a

theorem central (pn : 0 < n) (h : orbit grow j n < B*3^j) : orbit grow j n ∈ row n B j := by
  exact mem_row.mpr ⟨h, Same.refl _, unit_at pn⟩

end
end ConjectureLab.Collatz.Spectrum
