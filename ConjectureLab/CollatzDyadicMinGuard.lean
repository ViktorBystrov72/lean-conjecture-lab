module

public import ConjectureLab.CollatzDyadicMinLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A valuation bound for an odd start with no smaller even unit partner
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- Compare only with even positive integers prime to three. -/
def Guard (d x : ℕ) : Prop := ∀ y, ¬3 ∣ y →
    orbit grow d x = 2*orbit grow d y → x ≤ 2*y

theorem Guard.down (g : Guard d x) (l : i ≤ d) : Guard i x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  intro y u e
  apply g y u
  rw [grow_add,grow_add,e]
  simpa only [pow_one] using grow_scale j 1 (orbit grow i y)

theorem obstruction (p : 0 < x) (g : Guard (d+1) x)
    (h : 13*orbit grow (d+1) x ≤ 13*(3^(d+1)*x)+16^(d+1)) :
    ¬2^(4*(d+1)+1) ∣ orbit grow (d+1) x := by
  rintro ⟨z,e⟩
  have u : ¬3 ∣ z := fun a => unit_at p (Nat.succ_pos d) (e.symm ▸ dvd_mul_of_dvd_right a _)
  obtain ⟨y,v,a,b⟩ := large_offset u d
  have c : orbit grow (d+1) x = 2*orbit grow (d+1) y := by
    rw [a,e,pow_succ',mul_assoc]
  have f := Nat.mul_le_mul_left (3^(d+1)) (g y v c)
  rw [c,pow_succ 16] at h
  have t : 0 < 16^d := by positivity
  linarith only [f,b,h,t]

theorem guarded (o : ¬2 ∣ x) (g : Guard d x) :
    ¬2^(4*d+1) ∣ orbit grow d x ∧
    13*orbit grow d x ≤ 13*(3^d*x)+16^d := by
  have p : 0 < x := by omega
  induction d with
  | zero => simp [o,orbit]
  | succ d ih =>
    obtain ⟨b,c⟩ := ih (g.down (Nat.le_succ _))
    obtain ⟨t,y,r⟩ := read_exists p d
    have l : t ≤ 4*d := by
      by_contra! z
      exact b (r.div_iff.mpr z)
    have a : orbit grow (d+1) x = 3*orbit grow d x+2^t := by
      rw [Minima.read_step r,r.1]
      ring
    have m : 2^t ≤ 16^d := by
      simpa only [pow_mul,show (2:ℕ)^4=16 by rfl] using Nat.pow_le_pow_right (by decide : 0 < 2) l
    have h : 13*orbit grow (d+1) x ≤ 13*(3^(d+1)*x)+16^(d+1) := by
      rw [a,pow_succ,pow_succ]
      linarith only [c,m]
    exact ⟨obstruction p g h,h⟩

end
end ConjectureLab.Collatz.DyadicMin
