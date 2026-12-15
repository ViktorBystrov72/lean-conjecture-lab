module

public import ConjectureLab.CollatzDyadicMinOptimal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A unique odd optimizer at each odd unit target
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem low_scale (pn : 0 < n) (d i : ℕ) : low d (2^i*n) = 2^i*low d n := by
  rw [low,mul_left_comm,raise (enough pn d)]
  rfl

theorem drop_scale (pn : 0 < n) (d i : ℕ) : Drop d (2^i*n) ↔ Drop d n := by
  rw [Drop,low_scale pn,mul_left_comm (2^(3*d)),Drop]
  exact mul_lt_mul_iff_right₀ (Nat.two_pow_pos i)

theorem left_stays (p : 2^(4*d) ∣ orbit grow d n) : ¬Drop d (left d n) := by
  intro h
  have l : left d (2^(3*d)*n) ≤ low d (left d n) :=
    left_le (by rw [low_image,left_image,grow_scale])
  rw [raise p] at l
  exact not_lt_of_ge l h

theorem exists_odd (u : ¬3 ∣ z) (o : ¬2 ∣ z) (d : ℕ) :
    ∃ t x, Optimal d t x z := by
  obtain ⟨n,v,e⟩ := lift16 u d
  have a := left_stays (show 2^(4*d) ∣ orbit grow d n from ⟨z,e⟩)
  have p := left_pos (show 0 < n by omega) d
  obtain ⟨i,x,h,w⟩ := Nat.exists_eq_pow_mul_and_not_dvd p.ne' 2 (by decide)
  rw [w,drop_scale (by omega)] at a
  have g := (left_image d n).trans e
  rw [w,grow_scale] at g
  have b : Read d (2^i*x) (4*d) z := ⟨by rw [grow_scale,g],o⟩
  have l : i ≤ 4*d := b.div_iff.mp (by rw [grow_scale]; exact dvd_mul_right _ _)
  refine ⟨4*d-i,x,(optimal_iff h ⟨?_,o⟩).mpr a⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos i)
  rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le l]

theorem Optimal.time (a : Optimal d t x z) (o : ¬2 ∣ z) : d ≤ t ∧ t ≤ 4*d := by
  have r : Read d x t z := ⟨image_of_path a.path,o⟩
  have u := single_test a.odd ((optimal_iff a.odd r).mp a) d le_rfl
  rw [r.div_iff] at u
  exact ⟨a.path.2.symm.trans_le (oddSteps_le _ _),by omega⟩

end
end ConjectureLab.Collatz.DyadicMin
