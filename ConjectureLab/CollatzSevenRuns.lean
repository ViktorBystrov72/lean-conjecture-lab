module

public import ConjectureLab.CollatzSevenWeights
public import ConjectureLab.CollatzSevenPenalty
import Mathlib.Tactic.Linarith

/-!
# Counting ends of runs on a finite segment

Each unsafe window is charged to its first mark. If the mark occurs
strictly inside the window, it opens a run of marks. A mark at the
beginning of the window is covered by geometric decay within its run.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Seven
noncomputable section
open Finset

variable {Y T : ℕ → ℕ} {i j n : ℕ}

theorem starts_exact (r : Run Y T) (n : ℕ) :
    (starts Y (n+1)).card = (ends Y n).card + (if Y n % 8 = 7 then 1 else 0) := by
  induction n with
  | zero =>
    rw [starts,card_filter,sum_range_succ]
    simp [start,ends]
  | succ n ih =>
    have s : (starts Y (n+1+1)).card =
        (starts Y (n+1)).card + if start Y (n+1) then 1 else 0 := by
      rw [starts,starts,card_filter,card_filter,sum_range_succ]
    have e : (ends Y (n+1)).card =
        (ends Y n).card + if Y n % 16 = 7 then 1 else 0 := by
      rw [ends,ends,card_filter,card_filter,sum_range_succ]
    rw [s,e,ih]
    simp only [start,Nat.succ_ne_zero,false_or,Nat.add_sub_cancel]
    by_cases b : Y n % 8 = 7
    · have w := (next_seven r b).2
      split_ifs <;> omega
    have f : Y n % 16 ≠ 7 := by omega
    simp [b,f]

theorem starts_le (r : Run Y T) (p : 0 < n) :
    (starts Y n).card ≤ (ends Y n).card+1 := by
  cases n with
  | zero => omega
  | succ n =>
    rw [starts_exact r]
    have m : ends Y n ⊆ ends Y (n+1) := filter_subset_filter _
      (range_mono (Nat.le_succ _))
    have z := card_le_card m
    split <;> omega

def badcost (Y : ℕ → ℕ) (n i : ℕ) : ℝ :=
  marked Y i + ∑ j ∈ starts Y n, if i < j ∧ j ≤ i+45 then mass (Y i) else 0

private theorem cost_nonneg (Y : ℕ → ℕ) (i j : ℕ) :
    0 ≤ if i < j ∧ j ≤ i+45 then mass (Y i) else 0 := by
  split
  · exact mass_nonneg _
  exact le_rfl

theorem cost_le (Y : ℕ → ℕ) (n i : ℕ) : marked Y i ≤ badcost Y n i :=
  le_add_of_nonneg_right (sum_nonneg fun j _ => cost_nonneg Y i j)

theorem unsafe_cost (w : i+47 < n) (v : ¬ Safe (fun j => Y (i+j)) 47) :
    mass (Y i) ≤ badcost Y n i := by
  by_cases m : Y i % 8 = 7
  · simpa only [marked,ite_eq_left m] using cost_le Y n i
  unfold Safe at v
  push Not at v
  obtain ⟨k,hk,mk⟩ := v
  let S := (Icc i (i+45)).filter fun j => Y j % 8 = 7
  have a : S.Nonempty := ⟨i+k,mem_filter.mpr ⟨mem_Icc.mpr (by omega),mk⟩⟩
  let j := S.min' a
  have h : j ∈ S := min'_mem _ _
  obtain ⟨z,g⟩ := mem_filter.mp h
  obtain ⟨q,b⟩ := mem_Icc.mp z
  have f : i < j := lt_of_le_of_ne q (by intro e; exact m (e ▸ g))
  have t : Y (j-1) % 8 ≠ 7 := by
    intro e
    have p : j-1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr (by omega),e⟩
    have z' : j ≤ j-1 := min'_le _ _ p
    omega
  have p : j ∈ starts Y n := mem_filter.mpr ⟨mem_range.mpr (by omega),g,Or.inr t⟩
  have c := single_le_sum (s:=starts Y n) (f:=fun j =>
    if i < j ∧ j ≤ i+45 then mass (Y i) else 0) (fun j _ => cost_nonneg Y i j) p
  rw [ite_eq_left (And.intro f b)] at c
  rw [badcost]
  exact c.trans (le_add_of_nonneg_left (marked_nonneg Y i))

theorem cost_sum (r : Run Y T) (b : 47 ≤ n) (l : ∀ i < n, H ≤ Y i) :
    ∑ i ∈ range (n-47), badcost Y n i ≤ 36134/1000 * (starts Y n).card := by
  unfold badcost
  rw [sum_add_distrib,sum_comm (s:=range (n-47)) (t:=starts Y n)]
  have a : ∑ i ∈ range (n-47), marked Y i ≤ ∑ i ∈ range n, marked Y i :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _ => marked_nonneg Y i)
  have c : ∑ j ∈ starts Y n, (∑ i ∈ range (n-47),
        if i < j ∧ j ≤ i+45 then mass (Y i) else 0) ≤ ∑ _j ∈ starts Y n, (33134:ℝ)/1000 := by
    refine sum_le_sum fun j h => ?_
    have w := ahead r (by omega) l (mem_range.mp (mem_filter.mp h).1)
    linarith only [w]
  rw [sum_const,nsmul_eq_mul] at c
  linarith only [a,marked_sum r (by omega) l,marked_nonneg Y (n-1),c]

end
end ConjectureLab.Collatz.Returns.Seven
