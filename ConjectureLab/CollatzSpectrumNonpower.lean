module

public import ConjectureLab.CollatzSpectrumDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform loss until the restored orbit is a power of two
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


def Power (x : ℕ) : Prop := ∃ i, x = 2^i

theorem Power.later (p : Power x) (d : ℕ) : Power (orbit grow d x) := by
  obtain ⟨i,rfl⟩ := p
  exact ⟨_,grow_powers i d⟩

theorem Power.same (p : Power x) (q : Power y) (s : Same x y) : x = y := by
  obtain ⟨i,rfl⟩ := p
  obtain ⟨j,rfl⟩ := q
  exact le_antisymm (power_min s) (power_min s.symm)

theorem nonpower_step (px : 0 < x) (h : ¬ Power x) : 3*grow x ≤ 10*x := by
  obtain ⟨i,y,b,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd px.ne' 2 (by decide)
  have ne : y ≠ 1 := by
    rintro rfl
    exact h ⟨i,mul_one _⟩
  have e : grow (2^i*y) = 2^i*(3*y+1) := by
    have a := grow_scale 1 i y
    change grow _ = 2^i*grow y at a
    rwa [grow_odd (by omega : y%2=1)] at a
  rw [e,mul_left_comm 3,mul_left_comm 10]
  exact Nat.mul_le_mul_left _ (by omega)

theorem nonpower (px : 0 < x) (h : ¬ Power (orbit grow d x)) :
    3^(d+1)*orbit grow (d+1) x ≤ 10^(d+1)*x := by
  induction d generalizing x with
  | zero => exact nonpower_step px h
  | succ d ih =>
    have p : ¬ Power x := fun a => h (a.later _)
    have g : 0 < grow x := positive px 1
    rw [orbit,pow_succ' 3,mul_assoc,pow_succ 10,mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih g h)).trans
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (nonpower_step px p))

end
end ConjectureLab.Collatz.Spectrum
