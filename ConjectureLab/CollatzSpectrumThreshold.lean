module

public import ConjectureLab.CollatzSpectrumPeriodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A strict height threshold for finite row support
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem increases (pn : 0 < n) (j : ℕ) :
    3*orbit grow j n < orbit grow (j+1) n := by
  rw [grow_add]
  change 3*_ < grow _
  rw [grow,ite_eq_right (positive pn j).ne']
  exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)

theorem low_center (pn : 0 < n) (h : ¬ Below n B) (j : ℕ) :
    orbit grow j n < B*3^j := by
  by_contra! le
  apply h
  refine ⟨j+1,lt_of_le_of_lt ?_ (increases pn j)⟩
  rw [pow_succ',mul_left_comm]
  exact Nat.mul_le_mul_left _ le

theorem below_iff (pn : 0 < n) : Below n B ↔ ∃ D, Bound n B D := by
  constructor
  · intro h
    by_cases inj : InjectiveOrbit n
    · exact escape_bound pn inj h
    exact periodic_bound pn inj B
  rintro ⟨D,g⟩
  by_contra h
  exact (Nat.not_succ_le_self D) (g (central pn (low_center pn h (D+1))))

theorem below_level : Below n B ↔ ∃ j, (B:ℝ) < level j n := by
  unfold Below
  refine exists_congr fun j => ?_
  rw [level,lt_div_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

theorem no_cutoff (pn : 0 < n) (h : ¬ Below n B) (k y : ℕ)
    (s : Same (2^k*n) y) : y ∈ pool n B k := by
  obtain ⟨d,e⟩ := s
  refine mem_pool.mpr ⟨?_,d,e⟩
  have a := grow_lower y d
  rw [← e,grow_scale] at a
  apply Nat.lt_of_mul_lt_mul_left (a := 3^d)
  exact a.trans_lt ((Nat.mul_lt_mul_of_pos_left (low_center pn h d)
    (Nat.two_pow_pos k)).trans_eq (by ring))

end
end ConjectureLab.Collatz.Spectrum
