module

public import ConjectureLab.CollatzSpectrumPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact degree from any visit to one, including a negative clock difference
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


def stop (a s B j : ℕ) : Prop := 4^a*(B*3^j) ≤ 2^(s+2*j)

theorem stop_later (h : stop a s B i) (e : i ≤ j) : stop a s B j := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le e
  unfold stop at *
  rw [show s+2*(i+r)=s+2*i+2*r by omega,pow_add 2,pow_mul 2,pow_add 3,
    ← mul_assoc B,← mul_assoc (4^a)]
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) _)

theorem beyond (e : orbit grow a n = 2^s) (h : ¬ stop a s B i) :
    ∃ j ≥ i, (row n B j).Nonempty := by
  unfold stop at h
  push Not at h
  by_cases l : 2*a ≤ s+2*i
  · exact ⟨i,le_refl _,_,power_row e l h⟩
  let j := 2*a-s
  have g : s+2*j = 2*a+j := by unfold j; omega
  have p : 0 < B := Nat.pos_of_ne_zero (fun z => by simp [z] at h)
  refine ⟨j,by unfold j; omega,_,power_row e (by omega) ?_⟩
  rw [g,pow_add,pow_mul]
  exact Nat.mul_lt_mul_of_pos_left ((Nat.pow_lt_pow_left (by decide : 2 < 3)
    (by unfold j; omega : j ≠ 0)).trans_le (Nat.le_mul_of_pos_left _ p)) (by positivity)

theorem degree_iff (pn : 0 < n) (e : orbit grow a n = 2^s) :
    OrderAtMost (count n B) D ↔ stop a s B (D+1) := by
  rw [order_iff]
  constructor
  · intro h
    by_contra f
    obtain ⟨j,l,w,r⟩ := beyond e f
    have := h r
    omega
  intro h j w r
  by_contra! l
  have g := stop_later h (show D+1 ≤ j from l)
  have b := power_floor pn e (mem_row.mp r).2.1
  exact (Nat.mul_lt_mul_of_pos_left (mem_row.mp r).1 (by positivity : 0 < 4^a)).not_ge
    (le_trans g b)

theorem clock_degree (pn : 0 < n) (p : Path s a n 1) :
    OrderAtMost (count n B) D ↔ 4^a*(B*3^(D+1)) ≤ 2^(s+2*(D+1)) :=
  degree_iff pn (by simpa only [mul_one] using image_of_path p)

end
end ConjectureLab.Collatz.Spectrum
