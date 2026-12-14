module

public import ConjectureLab.CollatzContactCheapest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The least source maximizes the slope at a high target
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Contacts

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Minima Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

/-- The comparison is over all sources, with ties broken by the
smaller source. Only the number of odd inputs has a budget. -/
structure Best (B y x t j : ℕ) : Prop where
  maximal : ∀ ⦃z s i⦄, Path s i z y → i ≤ B → gain s i ≤ gain t j
  tie : ∀ ⦃z s i⦄, Path s i z y → i ≤ B → gain s i = gain t j → x ≤ z

theorem lower_index (p : Path t j x y) (b : j ≤ B) :
    (3:ℝ)^B * x ≤ index B t j * (y:ℝ) := by
  rw [← index_mul (s := t) b,mul_assoc]
  exact mul_le_mul_of_nonneg_left (gain_bound p) (Nat.cast_nonneg _)

theorem improve (p : Path t j x y) (b : j ≤ B) (q : Path s i z y)
    (a : i ≤ B) (u : 3^B ≤ y) (l : Descent.correction t x ≤ j)
    (w : gain t j < gain s i) : z < x := by
  have e := index_gap (p.2 ▸ oddSteps_le t x) (q.2 ▸ oddSteps_le s z) b a
    ((gain_iff b a).mp w)
  have g : (j:ℝ)+3*(index B s i:ℝ) < 3*(index B t j:ℝ) := by exact_mod_cast e
  have d : (3:ℝ)^B ≤ y := by exact_mod_cast u
  have v : (0:ℝ) < y := lt_of_lt_of_le (by positivity) d
  have m : (3:ℝ)^B * Descent.correction t x ≤ (j:ℝ)*y :=
    (mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ) ≤ 3^B)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left d (Nat.cast_nonneg _))
  have k : (z:ℝ) < x := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 3^B)
    linarith only [m,corrected p b,lower_index q a,mul_lt_mul_of_pos_right g v]
  exact_mod_cast k

theorem Cheapest.best (h : Cheapest B y x) (p : Path t j x y)
    (b : j ≤ B) (u : 3^B ≤ y) : Best B y x t j := by
  refine ⟨?_,fun _ _ _ q a _ => h q a⟩
  intro z s i q a
  have l := h.charge p b ((Nat.pow_le_pow_right (by decide) b).trans u)
  exact le_of_not_gt fun w => (h q a).not_gt (improve p b q a u l w)

theorem Best.cheapest (h : Best B y x t j) (p : Path t j x y)
    (b : j ≤ B) (u : 3^B ≤ y) : Cheapest B y x := by
  obtain ⟨z,s,i,q,a,l⟩ := cheapest_exists B y
  have e := h.tie q a (le_antisymm (h.maximal q a) ((l.best q a u).maximal p b))
  exact fun _ _ _ r c => e.trans (l r c)

theorem order_iff (p : Path t j x y) (b : j ≤ B) (u : 3^B ≤ y) :
    Best B y x t j ↔ Cheapest B y x :=
  ⟨fun h => h.cheapest p b u,fun h => h.best p b u⟩

end
end Contacts
end ConjectureLab.Collatz
