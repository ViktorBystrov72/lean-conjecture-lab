module

public import ConjectureLab.CollatzDyadicMinAttrition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The longest optimal clock gives a sharp uniform precision
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

def peak (d : ℕ) := (units d).sup (clock d)

theorem le_peak (a : v ∈ units d) : clock d v ≤ peak d :=
  le_sup (f := clock d) a

theorem at_peak (h : 0 < d) : ∃ v ∈ units d, clock d v = peak d := by
  have p : (units d).Nonempty := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
    rw [← card_pos,Census.unit_card]
    positivity
  obtain ⟨v,b,e⟩ := exists_mem_eq_sup (units d) p (clock d)
  exact ⟨v,b,e.symm⟩

theorem peak_bounds (h : 0 < d) : d ≤ peak d ∧ peak d ≤ 4*d := by
  obtain ⟨v,b,e⟩ := at_peak h
  rw [← e]
  exact ⟨(code_bounds h b).1,(code_bounds h b).2.1⟩

def Retain (d x : ℕ) := ¬2 ∣ x ∧ ¬Drop d x

theorem peak_precise (h : 0 < d) (b : Retain d x) :
    ¬2^(peak d+1) ∣ orbit grow d x := by
  obtain ⟨v,u,i,rfl⟩ := (classes h).mp b
  rw [(term_read h u i).div_iff]
  exact not_lt_of_ge (le_peak u)

theorem flip (h : 0 < d) (o : ¬2 ∣ i) :
    ∃ x, Retain d x ∧ ¬Retain d (2^(peak d)*i+x) := by
  obtain ⟨v,u,e⟩ := at_peak h
  have a := code h u
  rw [← e]
  have b : Read d (seed d v) (clock d v) (anchor d v) :=
    ⟨image_of_path a.path,anchor_odd _ _⟩
  refine ⟨seed d v,⟨a.odd,(optimal_iff a.odd b).mp a⟩,?_⟩
  intro c
  apply peak_precise h c
  rw [image_of_path (translate a.path i),← e,pow_succ]
  refine Nat.mul_dvd_mul (dvd_refl _) ?_
  have f := anchor_odd d v
  have g : ¬2 ∣ 3^d*i := Nat.prime_two.not_dvd_mul (power_odd _) o
  omega

end
end ConjectureLab.Collatz.DyadicMin
