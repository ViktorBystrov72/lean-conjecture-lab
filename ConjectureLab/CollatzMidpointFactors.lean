module

public import ConjectureLab.CollatzMidpointIsolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Distinct displacements have distinct larger factors

Unique factorization suffices, even though the choice between the two
outer starts can switch from one displacement to the next.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

theorem product_powers (e : 2^a*3^b = 2^c*3^d) : a = c ∧ b = d := by
  have cancel {i j k l : ℕ} (r : 2^i*3^j = 2^k*3^l) : i ≤ k := by
    apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    exact ((show Nat.Coprime 2 3 by decide).pow i l).dvd_of_dvd_mul_right
      (r ▸ dvd_mul_right _ _ : 2^i ∣ 2^k*3^l)
  have r := (cancel e).antisymm (cancel e.symm)
  subst c
  exact ⟨rfl,pow_right_injective₀ (by decide : 0 < (3:ℕ)) (by decide)
    (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) e)⟩

theorem direct_eq (e : (2:ℝ)^a/3^b = 2^c/3^d) : a = c ∧ b = d := by
  rw [div_eq_div_iff (by positivity) (by positivity)] at e
  obtain ⟨u,v⟩ := product_powers (show 2^a*3^d = 2^c*3^b by exact_mod_cast e)
  exact ⟨u,v.symm⟩

theorem crossed_eq (e : (2:ℝ)^a/3^b = 3^d/2^c) : a = c ∧ b = d := by
  rw [div_eq_div_iff (by positivity) (by positivity),← pow_add,← pow_add] at e
  obtain ⟨p,q⟩ := powers_eq (show 2^(a+c) = 3^(d+b) by exact_mod_cast e)
  omega

theorem factor_eq (e : factor a b = factor c d) : a = c ∧ b = d := by
  unfold factor at e
  rcases max_choice ((2:ℝ)^a/3^b) (3^b/2^a) with h|h <;>
    rcases max_choice ((2:ℝ)^c/3^d) (3^d/2^c) with l|l <;> rw [h,l] at e
  · exact direct_eq e
  · exact crossed_eq e
  · obtain ⟨u,v⟩ := crossed_eq e.symm
    exact ⟨u.symm,v.symm⟩
  apply direct_eq
  simpa only [inv_div] using congrArg Inv.inv e

def shifts (n : ℕ) : Set (ℕ × ℕ) := {z | Match n z.1 z.2}

theorem representatives (pn : 0 < n) (inj : InjectiveOrbit n) :
    ∃ X : ℕ × ℕ → ℕ,
      (∀ i ∈ shifts n, 0 < X i ∧ survival n ≤ survival (X i) ∧
        survival (X i) = factor i.1 i.2 * survival n) ∧
      (∀ i ∈ shifts n, ∀ j ∈ shifts n, Same (X i) (X j) → i = j) := by
  have w := (survival_positive_iff pn).mpr inj
  have h : ∀ i ∈ shifts n, ∃ x, 0 < x ∧ Linked n x ∧
      survival x = factor i.1 i.2 * survival n :=
    fun _ m => Match.outer m pn
  choose! X f using h
  refine ⟨X,?_,?_⟩
  · intro i hi
    obtain ⟨p,_,e⟩ := f i hi
    exact ⟨p,by rw [e]; exact le_mul_of_one_le_left w.le (one_le_factor _ _),e⟩
  intro i hi j hj s
  have h := s.weight (f i hi).1
  rw [(f i hi).2.2,(f j hj).2.2] at h
  exact Prod.ext_iff.mpr (factor_eq (mul_right_cancel₀ w.ne' h))

theorem finite (pn : 0 < n) (inj : InjectiveOrbit n) : (shifts n).Finite := by
  obtain ⟨B,h⟩ := some_threshold pn inj
  obtain ⟨X,f,g⟩ := representatives pn inj
  refine Set.Finite.of_injOn (f := X) ?_ ?_ (Set.finite_Iio B)
  · exact fun i hi => outer_bound h (f i hi).2.1
  intro i hi j hj e
  exact g i hi j hj (by rw [e]; exact Same.refl _)

end
end Midpoints
end ConjectureLab.Collatz
