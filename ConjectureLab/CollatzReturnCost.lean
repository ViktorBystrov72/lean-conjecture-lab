module

public import ConjectureLab.CollatzLaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost of an ordinary Collatz segment above a floor

We count an odd operation and its following division separately. Both
endpoints may be even, including the intermediate value skipped by the
shortcut map. No simplicity or return condition is needed.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

open Real Periods

variable {x y H i j k t d r : ℕ}

/-- All k+1 values, including the two endpoints, satisfy the floor. -/
def High (H x k : ℕ) : Prop := ∀ i ≤ k, H ≤ orbit step i x

/-- Counts of halvings and odd operations in chronological order. -/
def counts : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | k+1, x =>
    let v := counts k (step x)
    if x%2 = 0 then (v.1+1, v.2) else (v.1, v.2+1)

theorem travel (i j x : ℕ) :
    orbit step (i+j) x = orbit step j (orbit step i x) := by
  induction i generalizing x with
  | zero => simp [orbit]
  | succ i ih => rw [Nat.succ_add,orbit,orbit,ih]

theorem High.part (h : High H x k) (l : i+j ≤ k) :
    High H (orbit step i x) j := by
  intro s hs
  rw [← travel]
  exact h _ (by omega)

theorem High.start (h : High H x k) : H ≤ x := h 0 (Nat.zero_le _)

theorem High.tail (h : High H x (k+1)) : High H (step x) k :=
  fun i l => h (i+1) (Nat.succ_le_succ l)

theorem duration (a : counts k x = (t,d)) : k = t+d := by
  induction k generalizing x t d with
  | zero => simp [counts] at a; omega
  | succ k ih =>
    obtain ⟨p,u,e⟩ : ∃ p u, counts k (step x) = (p,u) := ⟨_,_,rfl⟩
    have b := ih e
    simp only [counts,e] at a
    split at a <;> simp only [Prod.mk.injEq] at a <;> omega

theorem log_change (p : 0 < H) (a : H ≤ x) (b : H ≤ y) (r : ℕ)
    (l : y ≤ x+r) : H*(log y-log x) ≤ r := by
  have px : (0:ℝ) < x := by exact_mod_cast p.trans_le a
  have py : (0:ℝ) < y := by exact_mod_cast p.trans_le b
  have ax : (H:ℝ) ≤ x := by exact_mod_cast a
  have ly : (y:ℝ) ≤ x+r := by exact_mod_cast l
  rw [← log_div py.ne' px.ne']
  calc
    _ ≤ H*((y:ℝ)/x-1) := mul_le_mul_of_nonneg_left
      (log_le_sub_one_of_pos (by positivity)) (by positivity)
    _ ≤ r := by
      rw [← div_self px.ne', ← sub_div, ← mul_div_assoc, div_le_iff₀ px]
      linarith only [mul_le_mul_of_nonneg_left ly (Nat.cast_nonneg H),
        mul_le_mul_of_nonneg_right ax (Nat.cast_nonneg r)]

private theorem odd_change (p : 0 < H) (a : H ≤ x) :
    0 ≤ H*(log (3*(x:ℝ)+1) - log 3 - log x) ∧
    H*(log (3*(x:ℝ)+1) - log 3 - log x) ≤ 1/3 := by
  have px : (0:ℝ) < x := by exact_mod_cast p.trans_le a
  have b := log_change (H:=3*H) (x:=3*x) (y:=3*x+1) (by omega)
    (by omega) (by omega) 1 le_rfl
  push_cast at b
  rw [log_mul (by norm_num) px.ne'] at b
  constructor
  · apply mul_nonneg (by positivity)
    have c := log_le_log (by positivity : (0:ℝ) < 3*x) (le_add_of_nonneg_right
      (by norm_num : (0:ℝ) ≤ 1))
    rw [log_mul (by norm_num) px.ne'] at c
    linarith only [c]
  linarith only [b]

theorem High.cost (h : High H x k) (p : 0 < H) (a : counts k x = (t,d)) :
    0 ≤ H*(log (orbit step k x) - log x + gap t d) ∧
    H*(log (orbit step k x) - log x + gap t d) ≤ (d:ℝ)/3 := by
  induction k generalizing x t d with
  | zero =>
    simp only [counts,Prod.mk.injEq] at a
    obtain ⟨rfl,rfl⟩ := a
    simp [gap,orbit]
  | succ k ih =>
    obtain ⟨s,u,e⟩ : ∃ s u, counts k (step x) = (s,u) := ⟨_,_,rfl⟩
    obtain ⟨l,b⟩ := ih h.tail e
    have f := h.start
    simp only [counts,e] at a
    rw [orbit]
    unfold gap at *
    split at a
    · rename_i even
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      have v : (x:ℝ) = 2*step x := by
        exact_mod_cast (show x = 2*step x by rw [step,ite_eq_left even]; omega)
      have q : (0:ℝ) < step x := by exact_mod_cast p.trans_le h.tail.start
      have g : log x = log 2 + log (step x) := by rw [v,log_mul (by norm_num) q.ne']
      rw [g,Nat.cast_add_one]
      constructor <;> linarith only [l,b]
    · rename_i odd
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj a
      have v : (step x:ℝ) = 3*x+1 := by rw [step,ite_eq_right odd]; push_cast; rfl
      have c := odd_change p f
      rw [← v] at c
      rw [Nat.cast_add_one]
      constructor <;> linarith only [l,b,c.1,c.2]

/-- A close return puts the pair of counts in a narrow strip. -/
theorem High.strip (h : High H x k) (p : 0 < H) (a : counts k x = (t,d))
    (l : orbit step k x ≤ x+r) (b : x ≤ orbit step k x+r) :
    -(r:ℝ) ≤ H*gap t d ∧ H*gap t d ≤ r+(d:ℝ)/3 := by
  have c := h.cost p a
  constructor
  · linarith only [c.1, log_change p h.start (h k le_rfl) r l]
  linarith only [c.2, log_change p (h k le_rfl) h.start r b]

end ConjectureLab.Collatz.Returns
