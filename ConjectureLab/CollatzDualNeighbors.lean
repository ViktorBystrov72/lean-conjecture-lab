module

public import ConjectureLab.CollatzDualBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Neighbouring inputs agree through the penultimate reading and have long delays
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

open Delays

def budget (d n m : ℕ) := (3^(d+2)+1)*radius d n m

theorem smaller_budget (l : budget d n m < 2^t) : radius d n m < 2^t :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans_lt l

theorem Seed.late (f : Seed x t d) (a : 0 < i) (b : i ≤ m)
    (g : budget d n m < 2^t) (h : j ≤ n) :
    2^t*3^j < orbit grow (d+j) (x+i) ∧ orbit grow (d+j) (x+i) < 2^t*(3^j+1) := by
  have l := smaller_budget g
  obtain ⟨u,v⟩ := f.right a b l (Nat.add_le_add_left h d)
  have q := Nat.le_mul_of_pos_left (2^t) (by positivity : 0 < 3^d)
  rw [pow_add 3 d j,mul_left_comm (2^t)] at u v
  refine ⟨Nat.lt_of_mul_lt_mul_left u,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=3^d)
  rw [mul_add (2^t),mul_one,mul_add]
  exact v.trans_lt (Nat.add_lt_add_left (l.trans_le q) _)

theorem Seed.same (f : Seed x t d) (a : 0 < i) (b : i ≤ m)
    (g : budget d n m < 2^t) (h : j ≤ d+2) :
    reading (x+i) j = reading x j := by
  rcases h.eq_or_lt with rfl|l
  · obtain ⟨u,v⟩ := f.late a b g (Nat.zero_le n)
    simp only [add_zero,pow_zero,mul_one] at u v
    rw [shifted (by omega),shifted f.clock.pos,position,position,f.clock.hit,
      Nat.log_pow (by decide),Nat.log_eq_of_pow_le_of_lt_pow u.le (by rw [pow_succ]; exact v)]
  apply common (by omega) f.clock.pos _ (f.close_left (radius_left d n m)) g l
  intro s r
  obtain ⟨u,v⟩ := f.right a b (smaller_budget g) (r.trans (Nat.le_add_right d n))
  exact ⟨v,u.le.trans (Nat.le_add_right _ _)⟩

theorem Seed.delay (f : Seed x t d) (a : 0 < i) (b : i ≤ m)
    (g : budget d n m < 2^t) (c : Clock (x+i) s k) :
    d+n < k ∧ t+n < s := by
  obtain ⟨u,v⟩ := f.late a b g le_rfl
  have z : d+n < k := by
    by_contra! h
    obtain ⟨j,r⟩ := Nat.exists_eq_add_of_le h
    rw [r,c.later] at u v
    have e : t < s+2*j :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((Nat.le_mul_of_pos_right (2^t) (by positivity : 0 < 3^n)).trans_lt u)
    obtain ⟨w,q⟩ := Nat.exists_eq_add_of_le e.le
    rw [q,pow_add] at u v
    have := Nat.lt_of_mul_lt_mul_left u
    have := Nat.lt_of_mul_lt_mul_left v
    omega
  have p := ordered c.pos z
  rw [position,position,c.hit,Nat.log_pow (by decide)] at p
  have e : 2^(t+n) ≤ orbit grow (d+n) (x+i) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)).trans u.le
  exact ⟨z,((Nat.le_log_iff_pow_le (by decide) (grows c.pos _).ne').mpr e).trans_lt p⟩

end
end ConjectureLab.Collatz.BinaryReadings
