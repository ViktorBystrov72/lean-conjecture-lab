module

public import ConjectureLab.CollatzBalancedFamilies
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A deterministic schedule and its cardinality bound

The analytic one-block estimate enters only as a hypothesis.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Balanced

open Partners Delays Finset Real

variable {x y z d t i j a L h : ℕ} {as : List ℕ} {Q : ℕ → ℕ → ℕ → Prop}
variable {A : ℕ → ℕ} {C r : ℝ}

/-- Put the remainder into the first block. The other blocks have size h. -/
def schedule (d h : ℕ) := (h+d%h) :: List.replicate (d/h-1) h

theorem schedule_sum (p : 0 < h) (l : h ≤ d) : (schedule d h).sum = d := by
  have q := Nat.div_pos l p
  have v := Nat.mod_add_div d h
  have g : (d/h-1)*h+h = h*(d/h) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel q,Nat.mul_comm]
  rw [schedule,List.sum_cons,List.sum_replicate,smul_eq_mul]
  omega

theorem schedule_range (p : 0 < h) (v : a ∈ schedule d h) : h ≤ a ∧ a < 2*h := by
  rw [schedule,List.mem_cons,List.mem_replicate] at v
  have := Nat.mod_lt d p
  omega

theorem rate_product (p : 0 ≤ r) (g : ∀ a ∈ as, r^a ≤ A a) :
    r^as.sum ≤ ((as.map A).prod : ℝ) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    rw [List.sum_cons,pow_add,List.map_cons,List.prod_cons,Nat.cast_mul]
    exact mul_le_mul (g a (List.mem_cons_self ..))
      (ih fun i v => g i (List.mem_cons_of_mem a v)) (by positivity) (by positivity)

theorem schedule_bound (p : 0 < h) (l : h ≤ d) (v : 0 ≤ r)
    (ok : ∀ a, h ≤ a → a < 2*h → Uniform Q A a)
    (rate : ∀ a, h ≤ a → a < 2*h → r^a ≤ A a) :
    ∃ S : Finset ℕ, r^d ≤ S.card ∧ ∀ x ∈ S,
      ¬3 ∣ x ∧ scan Q x 0 (schedule d h) ∧ forecast x=d ∧ Arrival x (3*d) := by
  have b (a) (ha : a ∈ schedule d h) := schedule_range p ha
  have g := forecast_count (as:=schedule d h) (fun a i => ok a (b _ i).1 (b _ i).2)
  obtain ⟨S,c,t⟩ := g
  have u := rate_product (as:=schedule d h) v (fun a i => rate a (b _ i).1 (b _ i).2)
  rw [schedule_sum p l] at u t
  exact ⟨S,u.trans (by exact_mod_cast c),t⟩

/-- A common rate over the entire schedule. -/
noncomputable def commonRate (C : ℝ) (h : ℕ) :=
  (4/3:ℝ)*exp (-C*√(log (2*h)/h))

theorem overhead (p : 0 < h) (l : h ≤ a) (u : a < 2*h) :
    √((a:ℝ)*log a) ≤ a*√(log (2*h)/h) := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast p
  have low : (h:ℝ) ≤ a := by exact_mod_cast l
  have hi : (a:ℝ) ≤ 2*h := by exact_mod_cast u.le
  have ap : 0 < (a:ℝ) := hp.trans_le low
  have hl := Real.log_le_log ap hi
  have nn := Real.log_nonneg (x:=2*h) (by
    have : (1:ℝ) ≤ h := by exact_mod_cast p
    linarith)
  have e : (a:ℝ)*log a ≤ (a:ℝ)^2*(log (2*h)/h) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    have s := mul_le_mul_of_nonneg_left hl (show 0 ≤ (a:ℝ)*h by positivity)
    have k := mul_le_mul_of_nonneg_right low (show 0 ≤ (a:ℝ)*log (2*h) by positivity)
    linarith only [s,k]
  have w := Real.sqrt_le_sqrt e
  rwa [Real.sqrt_mul (sq_nonneg (a:ℝ)),Real.sqrt_sq ap.le] at w

theorem rate_block (c : 0 ≤ C) (p : 0 < h) (l : h ≤ a) (u : a < 2*h) :
    commonRate C h ^ a ≤ (4/3:ℝ)^a*exp (-C*√((a:ℝ)*log a)) := by
  rw [commonRate,mul_pow,← Real.exp_nat_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (overhead p l u) c]

theorem analytic_bound (c : 0 ≤ C) (p : 0 < h) (l : h ≤ d)
    (ok : ∀ a, h ≤ a → a < 2*h → Uniform Q A a)
    (rate : ∀ a, h ≤ a → a < 2*h →
      (4/3:ℝ)^a*exp (-C*√((a:ℝ)*log a)) ≤ A a) :
    ∃ S : Finset ℕ, (4/3:ℝ)^d * exp (-C*d*√(log (2*h)/h)) ≤ S.card ∧
      ∀ x ∈ S, ¬3 ∣ x ∧ scan Q x 0 (schedule d h) ∧ forecast x=d ∧ Arrival x (3*d) := by
  have v : 0 ≤ commonRate C h := by unfold commonRate; positivity
  have g := schedule_bound p l v ok
    (fun a i j => (rate_block c p i j).trans (rate a i j))
  rw [commonRate,mul_pow,← Real.exp_nat_mul] at g
  rw [show -C*(d:ℝ)*√(log (2*h)/h) = d*(-C*√(log (2*h)/h)) by ring]
  exact g

end ConjectureLab.Collatz.Balanced
