module

public import ConjectureLab.CollatzSpectrumRun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrarily long runs of misleading finite comparisons
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


theorem many_right (pn : 0 < n) (r : 2^(k+1) ∣ n+1) (g : n+1 ≤ B) :
    2^(k/6) ≤ count n B k := by
  obtain ⟨S,t,h⟩ := grow_many pn (k/6) (le_refl _) (k := k) (by omega)
  rw [← t,count]
  refine card_le_card fun y a => ?_
  have c := (h y a).1
  obtain ⟨i,v⟩ := Nat.exists_eq_add_of_le (show k/6 ≤ k by omega)
  have e : orbit grow k (2^k*n) = orbit grow k y := by
    have z := congrArg (orbit grow i) c
    rwa [← grow_add,← grow_add,← v] at z
  exact mem_checked.mpr ⟨(run_block r e).2.trans_le (Nat.mul_le_mul_right _ g),e⟩

theorem wins (h : 36 ≤ k) : k+1 < 2^(k/6) := by
  have f (d : ℕ) (l : 6 ≤ d) : 6*d+6 < 2^d := by
    induction d, l using Nat.le_induction with
    | base => decide
    | succ d l ih => rw [pow_succ]; omega
  have := f (k/6) (by omega)
  omega

theorem misleads (h : 36 ≤ k) (pn : 0 < n) (r : 2^(k+1) ∣ n+1) (g : n+1 ≤ B) :
    ¬regular n B k := by
  rw [regular,empty_left r,zero_add,mul_one,not_le]
  exact (wins h).trans_le (many_right pn r g)

theorem long_run (H : ℕ) (h : 2 ≤ H) :
    ∃ n, 5 ≤ n ∧ ReachesOne step n ∧ 2^(H+1) ∣ n+1 ∧
      ∀ k, 36 ≤ k → k ≤ H → ¬regular n (n+1) k ∧ ¬regular n (outer n) k := by
  have a : 2 ≤ (2*1+1)*3^H := by
    have : 0 < 3^H := by positivity
    omega
  obtain ⟨n,s⟩ := BinaryReadings.seed a (BinaryReadings.exponent H 1)
  have p := s.clock.pos
  have e := s.eq
  have b : 2^(H+1) ∣ n+1 := by
    apply (Nat.Coprime.pow _ _ (show Nat.Coprime 2 3 by decide)).dvd_of_dvd_mul_left
    rw [e]
    exact dvd_add (Nat.pow_dvd_pow _ (Nat.le_add_right _ _)) (dvd_refl _)
  have g : 5 ≤ n := by
    have u := Nat.le_of_dvd (Nat.succ_pos n) b
    have v := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ H+1 by omega)
    omega
  refine ⟨n,g,(reaches_iff_grow p).mpr ⟨_,_,s.clock.hit⟩,b,?_⟩
  intro k t l
  have v := (Nat.pow_dvd_pow 2 (Nat.succ_le_succ l)).trans b
  exact ⟨misleads t p v le_rfl,misleads t p v (by unfold outer; omega)⟩

end
end ConjectureLab.Collatz.Spectrum
