module

public import ConjectureLab.CollatzDyadicMinTransfer
public import ConjectureLab.CollatzSlopeMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coding by ternary units and their least odd representatives
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

theorem power_odd (d : ℕ) : ¬2 ∣ (3:ℕ)^d := by
  induction d with
  | zero => decide
  | succ d ih => rw [pow_succ]; omega

/-- The least odd representative of a ternary residue in the first period. -/
def anchor (d v : ℕ) := if 2 ∣ v then 3^d+v else v

theorem anchor_odd (d v : ℕ) : ¬2 ∣ anchor d v := by
  have := power_odd d
  unfold anchor
  split <;> omega

theorem anchor_mod (l : v < 3^d) : anchor d v % 3^d = v := by
  unfold anchor
  split <;> simp [Nat.mod_eq_of_lt l]

theorem anchor_lt (l : v < 3^d) : anchor d v < 2*3^d := by
  unfold anchor
  split <;> omega

theorem anchor_unit (h : 0 < d) (a : ¬3 ∣ v) : ¬3 ∣ anchor d v := by
  have b : 3 ∣ 3^d := dvd_pow_self _ h.ne'
  unfold anchor
  split <;> omega

theorem decompose (o : ¬2 ∣ z) (d : ℕ) :
    ∃ i, z = 3^d*(2*i) + anchor d (z % 3^d) := by
  have a := Nat.div_add_mod z (3^d)
  have b := power_odd d
  obtain ⟨i,h⟩ : ∃ i, z/3^d = 2*i ∨ z/3^d = 2*i+1 := ⟨z/3^d/2,by omega⟩
  refine ⟨i,?_⟩
  rcases h with h|h
  · rw [h,← mul_assoc,mul_comm (3^d),mul_assoc] at a
    rw [← mul_assoc,mul_comm (3^d),mul_assoc]
    unfold anchor
    split <;> omega
  rw [h,mul_add,mul_one,← mul_assoc,mul_comm (3^d) 2,mul_assoc] at a
  rw [← mul_assoc,mul_comm (3^d) 2,mul_assoc]
  unfold anchor
  split <;> omega

theorem unit_residue (h : 0 < d) (u : ¬3 ∣ z) : z % 3^d ∈ units d := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
  intro c
  apply u
  exact (Nat.div_add_mod z (3^d)) ▸ dvd_add
    (dvd_mul_of_dvd_left (dvd_pow_self 3 h.ne') _) c

theorem code_exists (d v : ℕ) :
    ∃ t x, 0 < d → v ∈ units d → Optimal d t x (anchor d v) := by
  by_cases b : 0 < d ∧ v ∈ units d
  · obtain ⟨t,x,a⟩ := exists_odd (anchor_unit b.1 (mem_filter.mp b.2).2) (anchor_odd d v) d
    exact ⟨t,x,fun _ _ => a⟩
  exact ⟨0,0,fun h u => (b ⟨h,u⟩).elim⟩

def clock (d v : ℕ) := (code_exists d v).choose

def seed (d v : ℕ) := (code_exists d v).choose_spec.choose

theorem code (h : 0 < d) (u : v ∈ units d) :
    Optimal d (clock d v) (seed d v) (anchor d v) :=
  (code_exists d v).choose_spec.choose_spec h u

end
end ConjectureLab.Collatz.DyadicMin
