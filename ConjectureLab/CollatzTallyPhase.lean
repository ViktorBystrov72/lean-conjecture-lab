module

public import ConjectureLab.CollatzTallyDigits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Which reference position gets counted?

The potential is constant modulo the reference period on each
ternary cylinder of the reference lap. A hit places the potential
one unit above the corresponding reference level.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {X : ℕ → ℕ} {p u i a z x : ℕ}

theorem same_offset (c : Base X p u) : offset (roll X p) p = offset X p := by
  unfold Cuts.offset
  exact sup_congr rfl (fun i hi => roll_initial c.toLap (mem_range.mp hi).le)

theorem same_potential (c : Base X p u) (z : ℕ) : potential (roll X p) p z = potential X p z := by
  unfold potential
  rw [same_offset c]
  apply sum_congr rfl
  intro j hj
  rw [roll_initial c.toLap (mem_range.mp hj).le]

theorem level (c : Base X p u) (le : i ≤ p) :
    potential X p (X i) + i*u = potential X p (X 0) + p*weight X i := by
  have e := c.rim.exact c.region le
  have w : weight (roll X p) i = weight X i := by
    unfold weight
    apply sum_congr rfl
    intro j hj
    have lt := mem_range.mp hj
    rw [roll_initial c.toLap (lt.le.trans le),roll_initial c.toLap (lt.trans_le le)]
  rwa [same_potential c,same_potential c,roll_initial c.toLap le,roll_initial c.toLap
    (Nat.zero_le _),roll_weight c.toLap,w] at e

theorem cylinder (c : Base X p u) (inside : cover X p x) (head : z / 3^a = x) :
    potential X p z = potential X p x + p*a := by
  have lo : 3^a*x ≤ z := by rw [← head]; exact Nat.mul_div_le _ _
  have hi : z+1 ≤ 3^a*(x+1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mp (by omega)
  let H := offset X p
  have eq (j : ℕ) (hj : j ∈ range p) :
      scale H (X j) z = scale H (X j) x + a := by
    have long := mem_range.mp hj
    have bound : X j+1 ≤ 3^H := below_offset long
    apply le_antisymm
    · apply scale_le.mpr
      rw [pow_add,Nat.mul_comm (3^scale H (X j) x),Nat.mul_assoc]
      have v := Nat.mul_le_mul_left (3^a) (scale_spec H (X j) x)
      rw [Nat.mul_left_comm (3^a)] at v
      exact (Nat.mul_le_mul_left _ hi).trans v
    · apply (scale_add_le bound).mpr
      apply (edge_leaf c long.le).round c.region inside
      rw [pow_add,Nat.mul_assoc]
      exact (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le lo)
        (show 0 < 3^H by positivity)).trans_le (scale_spec _ _ _)
  have s := sum_congr rfl eq
  simpa only [sum_add_distrib,sum_const,card_range,smul_eq_mul,H,potential] using s

theorem code_level (c : Base X p u) (hi : High X p z) (li : i < p) (ei : X i%2 = 0)
    (head : z/3^a = X i+1) :
    potential X p z = potential X p (X i) + p*a + 1 := by
  have h := step_count c.toLap hi (shortcut_allowed z)
  have e := next_prefix (c.edge i li) (shortcut_allowed z) ei head
  rw [cylinder c (edge_leaf c li).1 e,one c ⟨i,li,ei,a,head⟩] at h
  have s := level c li.le
  have t := level c li
  have r : rise (X i) (X (i+1)) = 0 := by
    have := even_step (c.edge i li) ei
    simp [rise,show X (i+1) = X i/2 by omega]
  rw [weight_next,r,Nat.add_zero,Nat.succ_mul] at t
  rw [Nat.mul_add] at h
  omega

end
end Tally
end ConjectureLab.Collatz
