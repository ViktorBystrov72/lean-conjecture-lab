module

public import ConjectureLab.CollatzDyadicMinMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact period of the odd candidate sieve
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

theorem by_residue (h : 0 < d) :
    Retain d x ↔ ∃ v ∈ units d, x % 2^(clock d v+1) = seed d v := by
  rw [Retain,classes h]
  refine exists_congr fun v => and_congr_right fun u => ?_
  constructor
  · rintro ⟨i,rfl⟩
    rw [term,Nat.mul_add_mod,Nat.mod_eq_of_lt (code_bounds h u).2.2]
  intro e
  exact ⟨x/2^(clock d v+1),by rw [term,← e,Nat.div_add_mod]⟩

theorem periodic (h : 0 < d) (e : 2^(peak d+1) ∣ p) (x : ℕ) :
    Retain d (p+x) ↔ Retain d x := by
  rw [by_residue h,by_residue h]
  refine exists_congr fun v => and_congr_right fun u => ?_
  obtain ⟨j,rfl⟩ := (Nat.pow_dvd_pow 2 (Nat.succ_le_succ (le_peak u))).trans e
  rw [Nat.mul_add_mod]

theorem period_iff (h : 0 < d) :
    (∀ x, Retain d (p+x) ↔ Retain d x) ↔ 2^(peak d+1) ∣ p := by
  refine ⟨fun b => ?_,fun e => periodic h e⟩
  have repeats (i x : ℕ) : Retain d (i*p+x) ↔ Retain d x := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_mul,add_comm _ p,add_assoc,b,ih]
  by_contra n
  have a : p ≠ 0 := fun f => n (f.symm ▸ dvd_zero _)
  obtain ⟨t,u,o,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd a 2 (by decide)
  have l : t ≤ peak d := by
    by_contra! gt
    exact n (e.symm ▸ dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 gt) _)
  obtain ⟨x,c,f⟩ := flip h o
  apply f
  have g := (repeats (2^(peak d-t)) x).mpr c
  rwa [e,← mul_assoc,Nat.pow_sub_mul_pow 2 l] at g

end
end ConjectureLab.Collatz.DyadicMin
