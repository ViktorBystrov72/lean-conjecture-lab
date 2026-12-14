module

public import ConjectureLab.CollatzReturnProfiles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Discrepancy of a prefix threshold

Sum a length-j count over N shifts and exchange the two summations.
There are then j terms, each with a uniformly bounded error in N.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

def Stable (n x : ℕ) : Prop := ∀ i : ℕ,
  actual n (state i x) ∈ binary n ∧
  ∀ N : ℕ, |(wraps N (state i x):ℝ)-N*angle| ≤ 2

variable {x n : ℕ}

theorem Marked.stable (m : Marked x) (inj : InjectiveOrbit x) (n : ℕ) :
    ∃ J, ∀ j ≥ J, Stable n (state j x) := by
  obtain ⟨a,f⟩ := m.late inj n
  obtain ⟨b,g⟩ := late_drift (show (0:ℝ) < 1 by norm_num) inj
  refine ⟨max a b,fun j l i => ?_⟩
  rw [← state_add]
  refine ⟨f _ (by omega),fun N => ?_⟩
  have u := m.iterate (j+i)
  have h : driftAt (ticks N (state (j+i) x)) (state (j+i) x) < 1 := by
    rw [(ticks_spec (j+i) x).2.2]
    exact g _ (by have := (ticks_spec (j+i) x).1; omega) _
  have p := drift_nonneg u.pos (ticks N (state (j+i) x))
  obtain ⟨q,r⟩ := phase_range u.hit
  obtain ⟨s,t⟩ := phase_range (u.iterate N).hit
  rw [abs_le]
  constructor <;> linarith only [h,p,q,r,s,t,u.equation N]

theorem wraps_sum (j x : ℕ) :
    (wraps j x:ℝ) = ∑ i ∈ range j, (bitAt (state i x):ℝ) := by
  induction j with
  | zero => simp [wraps]
  | succ j ih =>
    rw [wraps_add,Nat.cast_add,ih,sum_range_succ]
    simp [wraps]

theorem swap (j N x : ℕ) :
    ∑ i ∈ range N, (wraps j (state i x):ℝ) =
    ∑ k ∈ range j, (wraps N (state k x):ℝ) := by
  simp only [wraps_sum,← state_add]
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun k _ => sum_congr rfl (fun i _ => by rw [add_comm i k]))

theorem Stable.bound (h : Stable n x) (j N : ℕ) :
    |(∑ i ∈ range N, (wraps j (state i x):ℝ))-N*(j*angle)| ≤ 2*j := by
  have g := sum_le_sum (s := range j) (fun i _ => (h i).2 N)
  have l := (abs_sum_le_sum_abs _ _).trans g
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_const,card_range,nsmul_eq_mul] at l
  rw [swap,mul_left_comm (N:ℝ),mul_comm (2:ℝ)]
  exact l

def vote (j x : ℕ) : ℝ := (wraps j x:ℝ)+1-upper j

theorem Stable.vote_bound (h : Stable n x) (j N : ℕ) :
    |(∑ i ∈ range N, vote j (state i x))-N*(1-border j)| ≤ 2*j := by
  simp only [vote,border,sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  convert h.bound j N using 2
  ring


end
end ReturnRotation
end ConjectureLab.Collatz
