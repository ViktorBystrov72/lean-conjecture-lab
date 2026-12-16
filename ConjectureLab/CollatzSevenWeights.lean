module

public import ConjectureLab.CollatzSevenBlock
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Weight of a run of three or more odd shortcut inputs

The first visit to 7 modulo 8 in a run pays for the preceding 45 positions.
Within each run of such visits the weights decay by a factor at most 2/3.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Seven
noncomputable section
open Finset

variable {Y T : ℕ → ℕ} {i j n : ℕ}

set_option maxHeartbeats 800000 in
private theorem forty_five : ∀ j : Fin 45, total j.val 45 ≤ 33134 := by
  decide +kernel

theorem ahead (r : Run Y T) (b : 45 ≤ n) (l : ∀ i < n, H ≤ Y i) (v : j < n) :
    1000 * ∑ i ∈ range (n-47), (if i < j ∧ j ≤ i+45 then mass (Y i) else 0) ≤ 33134 := by
  let a := j-45
  have p : a+45 ≤ n := by unfold a; omega
  have g := block (r.shift a) (by decide : 0 < 45) (by decide)
    (fun i h => l _ (by omega)) forty_five
  have sub : (range (n-47)).filter (fun i => i < j ∧ j ≤ i+45) ⊆ Ico a (a+45) := by
    intro i h
    obtain ⟨_,z⟩ := mem_filter.mp h
    rw [mem_Ico]
    unfold a
    omega
  rw [← sum_filter]
  have s := sum_le_sum_of_subset_of_nonneg (f:=fun i => mass (Y i)) sub
    (fun i _ _ => mass_nonneg _)
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left] at s
  exact le_trans (mul_le_mul_of_nonneg_left s (by norm_num)) (by exact_mod_cast g)

def marked (Y : ℕ → ℕ) (i : ℕ) : ℝ :=
  if Y i % 8 = 7 then mass (Y i) else 0

def start (Y : ℕ → ℕ) (i : ℕ) :=
  Y i % 8 = 7 ∧ (i = 0 ∨ Y (i-1) % 8 ≠ 7)

instance (Y : ℕ → ℕ) (i : ℕ) : Decidable (start Y i) := by unfold start; infer_instance

def starts (Y : ℕ → ℕ) (n : ℕ) := (range n).filter (start Y)
def ends (Y : ℕ → ℕ) (n : ℕ) := (range n).filter fun i => Y i % 16 = 7

theorem marked_nonneg (Y : ℕ → ℕ) (i : ℕ) : 0 ≤ marked Y i := by
  rw [marked]
  split
  · exact mass_nonneg _
  exact le_rfl

theorem next_seven (r : Run Y T) (p : Y i % 8 = 7) :
    3*Y i+1 = 2*Y (i+1) ∧ (Y (i+1) % 8 = 7 ↔ Y i % 16 = 15) := by
  have a := r.edge i
  have b : T i < T (i+1) := r.inc (Nat.lt_succ_self i)
  have h : T (i+1)-T i = 1 := by
    by_contra! w
    have f : 4 ∣ 3*Y i+1 := by
      rw [a]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 2 ≤ T (i+1)-T i by omega)) _
    omega
  rw [h,pow_one] at a
  exact ⟨a,by omega⟩

private theorem marked_step (r : Run Y T) (p : H ≤ Y (i+1)) :
    3 * marked Y (i+1) ≤ 2 * marked Y i + 3*(if start Y (i+1) then 1 else 0) := by
  by_cases a : Y (i+1) % 8 = 7
  · by_cases b : Y i % 8 = 7
    · have g : 3 * mass (Y (i+1)) ≤ 2 * mass (Y i) := by
        have v : (0:ℝ) < Y i := by exact_mod_cast (show 0 < Y i by omega)
        have w : (0:ℝ) < Y (i+1) := by exact_mod_cast (show 0 < Y (i+1) by omega)
        have e : 3*(Y i:ℝ) ≤ 2*Y (i+1) := by
          exact_mod_cast (Nat.le_succ _).trans_eq (next_seven r b).1
        rw [mass,mass,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ w v]
        linarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) H)]
      simpa [marked,start,a,b] using g
    have z : start Y (i+1) := ⟨a,Or.inr (by simpa using b)⟩
    rw [ite_eq_left z,marked,ite_eq_left a]
    linarith only [mass_le p,marked_nonneg Y i]
  rw [marked,ite_eq_right a,mul_zero]
  exact add_nonneg (mul_nonneg (by norm_num) (marked_nonneg Y i)) (by split <;> norm_num)

theorem marked_sum (r : Run Y T) (p : 0 < n) (l : ∀ i < n, H ≤ Y i) :
    (∑ i ∈ range n, marked Y i) + 2 * marked Y (n-1) ≤ 3 * (starts Y n).card := by
  cases n with
  | zero => omega
  | succ n =>
    clear p
    induction n with
    | zero =>
      by_cases p : Y 0 % 8 = 7
      · have s : start Y 0 := ⟨p,Or.inl rfl⟩
        rw [sum_range_succ,starts,← sum_boole,sum_range_succ]
        simp [s,marked,p]
        linarith only [mass_le (l 0 (by omega))]
      have s : ¬start Y 0 := fun t => p t.1
      rw [sum_range_succ,starts,← sum_boole,sum_range_succ]
      simp [s,marked,p]
    | succ n ih =>
      have h := ih (fun i v => l i (by omega))
      have e := marked_step (i:=n) r (l _ (by omega))
      have c : ((starts Y (n+1+1)).card:ℝ) = (starts Y (n+1)).card +
          (if start Y (n+1) then 1 else 0) := by
        rw [starts,starts,← sum_boole,← sum_boole,sum_range_succ]
      rw [c,sum_range_succ,Nat.add_sub_cancel]
      rw [Nat.add_sub_cancel] at h
      linarith only [h,e]

end
end ConjectureLab.Collatz.Returns.Seven
