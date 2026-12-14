module

public import ConjectureLab.CollatzCoalescenceBudget

/-!
# A deterministic deadline for a pair with bounded odd counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

variable {a b x y d t i n : ℕ}

theorem spend (h : 0 < gap a b x y)
    (u : a+oddSteps 1 x ≤ d) (v : b+oddSteps 1 y ≤ d) :
    2*cost d (a+oddSteps 1 x) (b+oddSteps 1 y) (shortcut x) (shortcut y) ≤
      cost d a b x y := by
  rw [← double_cost]
  have ev (w : ℕ) (hw : w%2=0) : 2*shortcut w = w := by simp [shortcut,hw]; omega
  have od (w : ℕ) (hw : w%2≠0) : 2*shortcut w = 3*w+1 := by simp [shortcut,hw]; omega
  by_cases l : x%2=0 <;> by_cases r : y%2=0 <;> simp [oddSteps,l,r] at u v ⊢
  · rw [ev x l,ev y r]
  · rw [ev x l,od y r]
    exact right_cost h u v
  · rw [od x l,ev y r]
    exact left_cost h u v
  rw [od x l,od y r]
  exact both_cost h u v

def bound (d : ℕ) := 4^d * product d

def state (d t x y : ℕ) := cost d (oddSteps t x) (oddSteps t y)
  (orbit shortcut t x) (orbit shortcut t y)

theorem state_step (u : oddSteps (t+1) x ≤ d) (v : oddSteps (t+1) y ≤ d)
    (h : ¬Meet t x y) : 2*state d (t+1) x y ≤ state d t x y := by
  rw [oddSteps_add] at u v
  simp only [state,oddSteps_add t 1,shortcut_orbit_add t 1]
  exact spend (separated h) u v

theorem earlier (h : ¬Meet t x y) (l : i ≤ t) : ¬Meet i x y := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  exact fun e => h (e.advance k)

theorem state_bound (u : oddSteps t x ≤ d) (v : oddSteps t y ≤ d) (h : ¬Meet t x y) :
    2^t * state d t x y ≤ bound d * Nat.dist x y := by
  induction t with
  | zero => simp [state,cost,budget,bound,orbit,oddSteps,gap_self]
  | succ t ih =>
    have e := earlier h (Nat.le_succ t)
    have a := (oddSteps_mono (Nat.le_succ t) _).trans u
    have b := (oddSteps_mono (Nat.le_succ t) _).trans v
    rw [pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ (state_step u v e)).trans (ih a b e)

theorem apart_bound (u : oddSteps t x ≤ d) (v : oddSteps t y ≤ d) (h : ¬Meet t x y) :
    2^t ≤ bound d * Nat.dist x y :=
  (Nat.le_mul_of_pos_right _ (least (separated h) d)).trans (state_bound u v h)

theorem deadline (u : oddSteps t x ≤ d) (v : oddSteps t y ≤ d)
    (h : bound d * Nat.dist x y < 2^t) : Meet t x y := by
  by_contra e
  exact h.not_ge (apart_bound u v e)

def horizon (d : ℕ) := Nat.log 2 (bound d)+1

theorem adjacent (u : oddSteps t x ≤ d) (v : oddSteps t (x+1) ≤ d)
    (l : horizon d ≤ t) : Meet t x (x+1) := by
  apply deadline u v
  rw [show Nat.dist x (x+1) = 1 by simp [Nat.dist],mul_one]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
    (Nat.pow_le_pow_right (by decide) l)

theorem interval (l : horizon d ≤ t) (h : ∀ i ≤ n, oddSteps t (x+i) ≤ d) :
    Fusion.Run t x n := by
  intro i hi
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨a,b⟩ := ih (by omega)
    obtain ⟨e,f⟩ := adjacent (h i (by omega))
      (by rw [add_assoc]; exact h (i+1) hi) l
    exact ⟨a.trans e,b.trans f⟩

end ConjectureLab.Collatz.Coalescence
