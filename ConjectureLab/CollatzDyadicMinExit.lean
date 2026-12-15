module

public import ConjectureLab.CollatzDyadicMinScore
public import ConjectureLab.CollatzRoughWords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every surviving class admits an immediate loss of optimality
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

theorem term_gap (d v s : ℕ) :
    ∃ i, 2^(s+1) ∣ 3*(3^d*(2*i)+anchor d v)+1 := by
  obtain ⟨b,h⟩ : 2 ∣ 3*anchor d v+1 := by have := anchor_odd d v; omega
  obtain ⟨i,_,e⟩ := Progressions.solve (Nat.two_pow_pos s)
    (Routing.pow32 (d+1) s).symm b 0
  have l : 2^s ∣ b+3^(d+1)*i := (e.dvd_iff (dvd_refl _)).mpr (dvd_zero _)
  refine ⟨i,?_⟩
  have q : 3*(3^d*(2*i)+anchor d v)+1 = 2*(b+3^(d+1)*i) := by
    rw [pow_succ']
    linarith only [h]
  rw [q,pow_succ']
  exact Nat.mul_dvd_mul (dvd_refl _) l

theorem immediate (h : 0 < d) (u : v ∈ units d) :
    ∃ i, Drop (d+1) (term d v i) := by
  obtain ⟨i,e⟩ := term_gap d v (4*(d+1))
  refine ⟨i,?_⟩
  by_contra b
  apply single_test (term_nodrop h u i).1 b (d+1) le_rfl
  rw [Minima.read_step (term_read h u i)]
  exact dvd_mul_of_dvd_right e _

theorem first_loss (h : 0 < d) (u : v ∈ units d) :
    ∃ r, ∀ x, x ≡ r [MOD 2^(4*(d+1)+1)] →
      (∃ i, x = term d v i) ∧ Drop (d+1) x := by
  obtain ⟨i,e⟩ := immediate h u
  refine ⟨term d v i,fun x a => ?_⟩
  have f : x % 2^(clock d v+1) = seed d v := by
    have b := a.of_dvd (Nat.pow_dvd_pow 2
      (show clock d v+1 ≤ 4*(d+1)+1 by have := (code_bounds h u).2.1; omega))
    change x % _ = term d v i % _ at b
    rwa [term,Nat.mul_add_mod,Nat.mod_eq_of_lt (code_bounds h u).2.2] at b
  have g : x = term d v (x/2^(clock d v+1)) := by rw [term,← f,Nat.div_add_mod]
  refine ⟨⟨_,g⟩,?_⟩
  by_contra c
  have z : Retain (d+1) x := ⟨by rw [g]; exact (term_nodrop h u _).1,c⟩
  obtain ⟨w,b,m⟩ := (by_residue (Nat.succ_pos d)).mp z
  have q := a.symm.of_dvd (Nat.pow_dvd_pow 2 (Nat.succ_le_succ (code_bounds (Nat.succ_pos d) b).2.1))
  exact ((by_residue (Nat.succ_pos d)).mpr ⟨w,b,Eq.trans q m⟩).2 e

end
end ConjectureLab.Collatz.DyadicMin
