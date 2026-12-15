module

public import ConjectureLab.CollatzSpectrumLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth from a common lower bound on all possible exceptions
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


def Floor (M : ℕ) : Prop := ∀ x, 0 < x → ¬ReachesOne step x → M ≤ x

theorem advance_miss (pn : 0 < n) (m : ¬ReachesOne step n) (j : ℕ) :
    ¬ReachesOne step (orbit grow j n) := by
  intro h
  obtain ⟨a,s,e⟩ := (reaches_iff_grow (positive pn j)).mp h
  exact m ((reaches_iff_grow pn).mpr ⟨j+a,s,by rwa [grow_add]⟩)

theorem partner_miss (pn : 0 < n) (m : ¬ReachesOne step n)
    (f : Same (orbit grow j n) w) : ¬ReachesOne step w := by
  obtain ⟨d,e⟩ := f
  exact witness_miss (k := 0) (d := d) (positive pn j) (advance_miss pn m j) (by simpa)

theorem Floor.single {M : ℕ} (h : Floor M) (pn : 0 < n) (m : ¬ReachesOne step n) :
    M * grow n ≤ (3*M+1)*n := by
  obtain ⟨i,x,b,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pn.ne' 2 (by decide)
  have lo := h x (by omega) (scale_miss m)
  have e : grow (2^i*x) = 2^i*(3*x+1) := by
    have a := grow_scale 1 i x
    change grow _ = 2^i*grow x at a
    rwa [grow_odd (by omega : x%2=1)] at a
  rw [e,mul_left_comm M,mul_left_comm (3*M+1)]
  exact Nat.mul_le_mul_left _ (by nlinarith)

theorem Floor.growth {M : ℕ} (h : Floor M) (pn : 0 < n) (m : ¬ReachesOne step n)
    (d : ℕ) : M^d * orbit grow d n ≤ (3*M+1)^d*n := by
  induction d with
  | zero => simp [orbit]
  | succ d ih =>
    have b := h.single (positive pn d) (advance_miss pn m d)
    rw [grow_add,pow_succ,pow_succ',mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left _ b).trans
      (by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ ih)

end
end ConjectureLab.Collatz.Spectrum
