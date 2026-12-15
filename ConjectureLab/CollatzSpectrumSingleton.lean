module

public import ConjectureLab.CollatzSpectrumExtension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# At most one leading endpoint for a short increase in cutoff
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


/-- A partner of a power of two in this short interval is the
power itself. One nonpower step would cost a factor of at least 6/5. -/
theorem isolated (s : Same (2^i) w) (h : 5*w < 6*2^i) : w = 2^i := by
  by_cases a : Power w
  · exact a.same ⟨_,rfl⟩ s.symm
  have b := nonpower_step (s.pos (Nat.two_pow_pos _)) a
  have p := s.iterate 1
  rw [grow_powers] at p
  have g := power_min p
  rw [pow_add 2] at g
  change 2^i * 2^2 ≤ grow w at g
  omega

theorem stop_root (p : 0 < B) (h : stop a s B (D+1)) : 2*a ≤ s+2*D := by
  by_contra! b
  have low : 2^(s+2*D+1) ≤ 4^a := by
    simpa only [pow_mul,show (2:ℕ)^2=4 by rfl] using
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show s+2*D+1 ≤ 2*a from b))
  unfold stop at h
  rw [show s+2*(D+1)=s+2*D+2 by omega,pow_add 2,pow_succ 3] at h
  rw [pow_succ] at low
  have t : 0 < B*3^D := by positivity
  have lo : 4^a ≤ 4^a*(B*3^D) := Nat.le_mul_of_pos_right _ t
  have g : 0 < 4^a := by positivity
  linarith only [lo,low,h,g]

theorem singleton_top (e : orbit grow a n = 2^s) (pn : 0 < n)
    (h : stop a s n (D+1)) (r : 5*B ≤ 6*n) (v : w ∈ row n B (D+1)) :
    w = 2^(s+2*(D+1)-2*a) := by
  obtain ⟨lt,f,_⟩ := mem_row.mp v
  have l := stops_above pn h
  have q := power_witness e l
  apply isolated (q.symm.trans f)
  apply Nat.lt_of_mul_lt_mul_left (a := 4^a)
  have g : 4^a*2^(s+2*(D+1)-2*a) = 2^(s+2*(D+1)) := by
    rw [show (4:ℕ)=2^2 by rfl,← pow_mul,← pow_add,Nat.add_sub_of_le l]
  unfold stop at h
  rw [mul_left_comm (4^a) 6,g]
  linarith only [h,Nat.mul_le_mul_left (4^a*3^(D+1)) r,
    Nat.mul_lt_mul_of_pos_left lt (show 0 < 4^a by positivity)]

end
end ConjectureLab.Collatz.Spectrum
