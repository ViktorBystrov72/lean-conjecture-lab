module

public import ConjectureLab.CollatzIncrementLift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two adjacent optimal depths at the same odd target
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

structure Pair (d t s x y z : ℕ) : Prop where
  odd : ¬2 ∣ z
  longer : Optimal (d+1) t x z
  shorter : Optimal d s y z

theorem pair_exists (h : Live d x) : ∃ t s y z, Pair d t s x y z := by
  obtain ⟨t,z,r⟩ := read_exists h.pos (d+1)
  obtain ⟨s,y,b⟩ := exists_odd (r.unit h.pos (by omega)) r.2 d
  exact ⟨t,s,y,z,r.2,(optimal_iff h.2.1 r).mpr h.2.2,b⟩

theorem Pair.weak (p : Pair d t s x y z) : Retain (d+1) x ∧ Retain d y :=
  ⟨⟨p.longer.odd,(optimal_iff p.longer.odd ⟨image_of_path p.longer.path,p.odd⟩).mp p.longer⟩,
    ⟨p.shorter.odd,(optimal_iff p.shorter.odd ⟨image_of_path p.shorter.path,p.odd⟩).mp p.shorter⟩⟩

theorem Pair.value_eq (p : Pair d t s x y z) :
    2^s * value d (grow x) = (2:ℝ)^t*y := by
  have px : 0 < x := by have := p.longer.odd; omega
  have g : 0 < grow x := positive px 1
  have eq := image_of_path p.longer.path
  have r : Read d (grow x) t z := ⟨eq,p.odd⟩
  have u := r.div_iff.mp (time_divides g d)
  have l := (p.shorter.time p.odd).2
  have a := (left_optimal g r p.shorter (3*d)).mpr (by omega)
  rw [pow_add,mul_assoc] at a
  rw [value,← mul_div_assoc,div_eq_iff (by positivity),mul_comm _ ((2:ℝ)^(3*d))]
  exact_mod_cast a

theorem Pair.upper (p : Pair d t s x y z) : 2^t*y ≤ 2^s*(3*x+1) := by
  have h := value_upper d (grow x)
  have b := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^s by positivity)
  rw [p.value_eq,grow_odd (by have := p.longer.odd; omega : x%2 = 1)] at b
  exact_mod_cast b

theorem Pair.lower (p : Pair d t s x y z) (l : 0 < d) :
    2^s*(16*x) ≤ 2^t*back y := by
  have e : orbit grow (d+1) (back y) = 2^(4+s)*z := by
    rw [back_image p.shorter.odd l,image_of_path p.shorter.path,pow_add,mul_assoc]
  have py : 0 < back y := by unfold back; split_ifs <;> omega
  have h := p.longer.least (path_to_odd py e p.odd)
  rwa [add_comm,pow_add,mul_assoc] at h

end
end ConjectureLab.Collatz.Increments
