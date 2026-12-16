module

public import ConjectureLab.CollatzOddBudgetRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correcting an early reading with the two-path meeting estimate

The compared states can carry different counts already spent. A
candidate in a row before the exact one has a strictly smaller
remaining cost than the time available at the product bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddBudget

open Partners Delays Coalescence

variable {x y z v r i j L M a b q W R s u t d k w : ℕ}

theorem next_unit (p : 0 < a → ¬3 ∣ x) :
    0 < a+oddSteps 1 x → ¬3 ∣ shortcut x := by
  by_cases l : x%2 = 0
  · simp only [oddSteps,l,ite_true,add_zero,shortcut]
    intro e
    have := p e
    omega
  simp only [oddSteps,l,ite_false,zero_add,shortcut]
  omega

/-- Meeting with previously spent counters. -/
theorem prefix_cost (p : 0 < a → ¬3 ∣ x) (q : 0 < b → ¬3 ∣ y)
    (u : a+oddSteps t x ≤ M) (v : b+oddSteps t y ≤ M)
    (h : cost M a b x y < 2^t) :
    a+oddSteps t x = b+oddSteps t y ∧ orbit shortcut t x = orbit shortcut t y := by
  by_cases g : gap a b x y = 0
  · obtain ⟨rfl,rfl⟩ := (gap_zero p q).mp g
    exact ⟨rfl,rfl⟩
  have pos := Nat.pos_of_ne_zero g
  induction t generalizing a b x y with
  | zero => exact False.elim (h.not_ge (least pos M))
  | succ t ih =>
    rw [Nat.add_comm t 1,oddSteps_add 1 t,← add_assoc] at u v
    rw [Nat.add_comm t 1,oddSteps_add 1 t,oddSteps_add 1 t,← add_assoc,← add_assoc,
      shortcut_orbit_add 1 t,shortcut_orbit_add 1 t]
    change a+oddSteps 1 x+oddSteps t (shortcut x) ≤ M at u
    change b+oddSteps 1 y+oddSteps t (shortcut y) ≤ M at v
    have l := next_unit p
    have e := next_unit q
    by_cases d : gap (a+oddSteps 1 x) (b+oddSteps 1 y) (shortcut x) (shortcut y) = 0
    · obtain ⟨f,k⟩ := (gap_zero l e).mp d
      change a+oddSteps 1 x+oddSteps t (shortcut x) = b+oddSteps 1 y+oddSteps t (shortcut y) ∧
        orbit shortcut t (shortcut x) = orbit shortcut t (shortcut y)
      rw [f,k]
      exact ⟨rfl,rfl⟩
    have c := spend (d:=M) pos (by omega) (by omega)
    rw [pow_succ'] at h
    exact ih l e u v (Nat.lt_of_mul_lt_mul_left (c.trans_lt h)) d (Nat.pos_of_ne_zero d)

/-- The product used in the deadline has at least three bits per term. -/
theorem bound_part (a b : ℕ) : 2^(3*a)*bound b ≤ bound (a+b) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ,pow_add,show a+1+b=a+b+1 by omega]
    have l : 2 ≤ 1+3^(a+b) := Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) 1
    have s : 8*bound (a+b) ≤ bound (a+b+1) := by
      rw [bound,bound,pow_succ',product]
      calc
        _ = (4*4^(a+b))*(2*product (a+b)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ l)
    rw [mul_comm (2^(3*a)),mul_assoc]
    exact (Nat.mul_le_mul_left (2^3) ih).trans s

theorem enough (h : bound M ≤ 2^R) : 3*M ≤ R := by
  have l := bound_part M 0
  rw [add_zero,show bound 0 = 1 by rfl,mul_one] at l
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (l.trans h)

theorem Close.gap_lt (p : Close W a b y) (c : Read W (3*a) a a x) :
    gap a b x y < 4^(b-a) := by
  have l := Nat.mul_le_mul_left (3^(b-a)) c.lo
  have h := Nat.mul_lt_mul_of_pos_left c.hi (by positivity : 0 < (3:ℕ)^(b-a))
  simp only [Nat.sub_self,pow_zero,one_mul] at l h
  rw [mul_left_comm _ (2^(3*a)),← mul_assoc,← pow_add,Nat.sub_add_cancel p.cnt] at l
  rw [mul_left_comm _ (2^(3*a)),mul_add,← mul_assoc _ (3^a),← pow_add,Nat.sub_add_cancel p.cnt,
    mul_comm (3^(b-a)) (2^(3*a))] at h
  have f := Nat.mul_le_mul_left (2^(3*a)) (Nat.pow_le_pow_left (by decide : 3 ≤ 4) (b-a))
  rw [gap_of_le p.cnt]
  suffices e : 2^(3*a)*Nat.dist (3^(b-a)*x) y < 2^(3*a)*4^(b-a) from
    Nat.lt_of_mul_lt_mul_left e
  rw [← Nat.dist_mul_left]
  have := p.lo
  have := p.hi
  unfold Nat.dist
  omega

theorem Close.cost_lt (p : Close W a b y) (c : Read W (3*a) a a x)
    (u : b ≤ M) (h : bound M ≤ 2^R) : cost M a b x y < 2^(R-3*a) := by
  have l : cost M a b x y < bound (M-a) := by
    calc
      _ < budget M a b * 4^(b-a) :=
        Nat.mul_lt_mul_of_pos_left (p.gap_lt c) (budget_pos _ _ _)
      _ = _ := by
        rw [budget,bound,max_eq_right p.cnt,min_eq_left p.cnt,mul_right_comm,← pow_add,
          show M-b+(b-a)=M-a by have := p.cnt; omega]
  have ab : a ≤ M := p.cnt.trans u
  have f := bound_part a (M-a)
  rw [Nat.add_sub_cancel' ab] at f
  have e := Nat.mul_le_mul_left 3 ab
  have t := enough h
  have k : 2^R = 2^(3*a)*2^(R-3*a) := by
    rw [← pow_add,Nat.add_sub_cancel' (e.trans t)]
  rw [k] at h
  exact l.trans_le (Nat.le_of_mul_le_mul_left (f.trans h) (Nat.two_pow_pos _))

end ConjectureLab.Collatz.OddBudget
