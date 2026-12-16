module

public import ConjectureLab.CollatzSparseLiftClasses
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting successful lifts in a full block

A length t range of neighboring exponents gives disjoint events.
Every event contributes many lifts over the fixed parent width.
All bounds are finite inequalities over the natural numbers.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts

open Frontier Finset

noncomputable section

variable {n m a b c x y z k h i j u v s t r d q w : ℕ}

open scoped Classical

def mark (n k a : ℕ) := if Good n k a then 1 else 0

theorem mark_shift (n k a : ℕ) (le : a ≤ s) (j : ℕ) :
    mark (n+Frontier.period s*j) k a=mark n k a := by
  have dv : Frontier.period a ∣ Frontier.period s :=
    Nat.mul_dvd_mul_left 2 (pow_dvd_pow 3 le)
  have back : Good (n+Frontier.period s*j) k a → Good n k a :=
    fun f => f.periodic (Nat.add_modEq_left_iff.mpr (dv.trans (dvd_mul_right _ _)))
  have same : Good (n+Frontier.period s*j) k a ↔ Good n k a := ⟨back,fun f => f.shift le j⟩
  simp only [mark,same]

def wins (k d t s n : ℕ) := ∑ i ∈ range t, mark n k (s+i+(d+1))

theorem wins_shift (k d t s n j : ℕ) :
    wins k d t s (n+Frontier.period (s+(d+t))*j)=wins k d t s n := by
  unfold wins
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  exact mark_shift _ _ _ (by omega) _

theorem unique_le (fit : 3^(t-1) ≤ 2^(k+2)) (le : i ≤ j) (lt : j < t)
    (a1 : Good n k (s+i+(d+1))) (a2 : Good n k (s+j+(d+1))) : i=j := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [show s+(i+h)+(d+1)=s+i+(d+1)+h by omega] at a2
  have := a1.separate a2 ((Nat.pow_le_pow_right (by decide) (by omega)).trans fit)
  omega

theorem wins_le (n s d : ℕ) (fit : 3^(t-1) ≤ 2^(k+2)) : wins k d t s n ≤ 1 := by
  by_cases ex : ∃ i < t, Good n k (s+i+(d+1))
  · obtain ⟨i,hi,g⟩ := ex
    unfold wins
    rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [mark,g]
    intro j hj ne
    rw [mem_range] at hj
    apply ite_eq_right
    intro h
    rcases le_total i j with le|le
    · exact ne (unique_le fit le hj g h).symm
    exact ne (unique_le fit le hi h g)
  have z : wins k d t s n=0 := by
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right (fun g => ex ⟨i,mem_range.mp hi,g⟩)
  omega

theorem sum_grid (f : ℕ → ℕ) (a b : ℕ) :
    ∑ i ∈ range (a*b), f i = ∑ i ∈ range a, ∑ j ∈ range b, f (i+a*j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ,sum_add_distrib]
    exact congrArg (_+·) (sum_congr rfl (fun i _ => by rw [add_comm (a*b)]))

def samples (n s d : ℕ) (f : ℕ → ℕ) :=
  ∑ j ∈ range (3^d), f (n+Frontier.period s*j)

theorem samples_split (n s i j : ℕ) (f : ℕ → ℕ) :
    samples n s (i+j) f = samples n s i (fun m => samples m (s+i) j f) := by
  unfold samples
  rw [pow_add,sum_grid]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [period_add]
  congr 1
  ring

theorem samples_constant (n s d : ℕ) (f : ℕ → ℕ)
    (same : ∀ i, f (n+Frontier.period s*i)=f n) :
    samples n s d f=3^d*f n := by
  simp [samples,same]

theorem samples_mono (n s d : ℕ) {f g : ℕ → ℕ} (le : ∀ m, f m ≤ g m) :
    samples n s d f ≤ samples n s d g :=
  sum_le_sum fun _ _ => le _

theorem samples_mark (n s : ℕ) (gap : 2^(k+4) < 3^d) :
    1 ≤ samples n s (d+1) (fun m => mark m k (s+(d+1))) := by
  obtain ⟨i,lt,g⟩ := lift n s gap
  have h : mark (n+Frontier.period s*i) k (s+(d+1))=1 := ite_eq_left g
  exact h.ge.trans (single_le_sum (f:=fun j => mark (n+Frontier.period s*j) k (s+(d+1)))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr lt))

theorem samples_column (n s : ℕ) (gap : 2^(k+4) < 3^d) (hi : i < t) :
    3^(t-1) ≤ samples n s (d+t) (fun z => mark z k (s+i+(d+1))) := by
  let r := t-i-1
  let f := fun z => mark z k (s+i+(d+1))
  have each (m : ℕ) : 3^r ≤ samples m (s+i) (d+1+r) f := by
    rw [samples_split]
    have expand : samples m (s+i) (d+1) (fun z => samples z (s+i+(d+1)) r f) =
        3^r*samples m (s+i) (d+1) f := by
      unfold samples
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      exact samples_constant (m+Frontier.period (s+i)*j) (s+i+(d+1)) r f
        (fun l => mark_shift _ _ _ le_rfl l)
    rw [expand]
    exact Nat.le_mul_of_pos_right _ (samples_mark m (s+i) gap)
  change _ ≤ samples n s (d+t) f
  rw [show d+t=i+(d+1+r) by unfold r; omega,samples_split]
  have u := samples_mono n s i (f:=fun _ => 3^r) each
  rw [samples_constant _ _ _ _ (fun _ => rfl),← pow_add,
    show i+r=t-1 by unfold r; omega] at u
  exact u

theorem samples_wins (n s t : ℕ) (gap : 2^(k+4) < 3^d) :
    t*3^(t-1) ≤ samples n s (d+t) (wins k d t s) := by
  unfold samples wins
  rw [sum_comm]
  have v := sum_le_sum (s:=range t) (f:=fun _ => 3^(t-1))
    (g:=fun i => samples n s (d+t) (fun z => mark z k (s+i+(d+1))))
    (fun _ hi => samples_column n s gap (mem_range.mp hi))
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_id,samples] using v

end
end ConjectureLab.Collatz.Sparse.HeightGrid.Positive.TwoRuns.Lifts
