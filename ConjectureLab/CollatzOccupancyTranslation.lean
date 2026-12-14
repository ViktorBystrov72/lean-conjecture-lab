module

public import ConjectureLab.CollatzOccupancySummable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Mixed moments on any interval of binary width

The initial point need not lie far from zero. All residues
in the selected set are distinct.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Occupancy

noncomputable section

open Finset Filter Descent Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}

def Inside (B k : ℕ) (S : Finset ℕ) := ∀ x ∈ S, B ≤ x ∧ x < B+2^k

theorem Inside.subset {s : Finset ℕ} (a : Inside B k S) (h : s ⊆ S) : Inside B k s :=
  fun x b => a x (h b)

theorem Inside.separate (a : Inside B k S) (hx : x ∈ S) (hy : y ∈ S) (l : x < y) :
    x % 2^k ≠ y % 2^k := by
  intro eq
  have d := (Nat.modEq_iff_dvd' l.le).mp (show x ≡ y [MOD 2^k] from eq)
  have := Nat.le_of_dvd (by omega : 0 < y-x) d
  have := a x hx
  have := a y hy
  omega

theorem Inside.inj (a : Inside B k S) : Set.InjOn (fun x => x % 2^k) ↑S := by
  intro x hx y hy e
  rcases lt_trichotomy x y with l|l|l
  · exact (a.separate hx hy l e).elim
  · exact l
  exact (a.separate hy hx l e.symm).elim

theorem Inside.size (a : Inside B k S) : S.card ≤ 2^k := by
  rw [← card_image_of_injOn a.inj]
  refine le_trans (card_le_card ?_) (card_range (2^k)).le
  exact image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))

def value (k x : ℕ) := mix above below (Peaks.slope k x) (low k x)

theorem value_nonneg (k x : ℕ) : 0 ≤ value k x :=
  (mix_pos (low_pos k x) (low_le le_rfl) _ _).le

theorem value_mod (k x : ℕ) : value k (x % 2^k) = value k x := by
  simp only [value,Peaks.slope,low_mod,(shortcut_digit_split k x).1]

theorem Inside.total (a : Inside B k S) :
    ∑ x ∈ S, value k x ≤ joint above below k := by
  calc
    _ = ∑ y ∈ S.image (fun x => x % 2^k), value k y := by
      rw [sum_image a.inj]
      exact sum_congr rfl fun x _ => (value_mod k x).symm
    _ ≤ ∑ y ∈ range (2^k), value k y := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => value_nonneg k i)
      exact image_subset_iff.mpr fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
    _ = _ := rfl

end
end Occupancy
end ConjectureLab.Collatz
