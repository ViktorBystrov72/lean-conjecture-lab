module

public import ConjectureLab.CollatzOctavePacking
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Trimming the high ends of a window

The deficit below a chosen target is charged to an interior block
with two low endpoints. Each fixed pair of trims can be summed by
the terminal packing bound.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Octave

open Finset

def tally (m : ℕ) (Y : ℕ → ℕ) (i w : ℕ) :=
  count m (fun j => Y (i+j)) w

def debt (m : ℕ) (Y : ℕ → ℕ) (i w u : ℕ) :=
  if level m (Y i) = 0 ∧ level m (Y (i+(w-1))) = 0 then u-tally m Y i w else 0

def bill (M w u : ℕ) :=
  capacity M (w-1) * (slots (w-1)+u).choose (slots (w-1)+1)

def budget (M w u : ℕ) :=
  ∑ s ∈ range u, (s+1)*bill M (w-s) (u-s)

variable {m M i j w l h u : ℕ} {Y T : ℕ → ℕ}

theorem tally_first (m : ℕ) (Y : ℕ → ℕ) (i w : ℕ) :
    tally m Y i (w+1) = tally m Y (i+1) w + flag m (Y i) := by
  unfold tally count
  rw [sum_range_succ']
  simp only [Nat.add_assoc,Nat.add_comm 1,add_zero]

theorem tally_last (m : ℕ) (Y : ℕ → ℕ) (i w : ℕ) :
    tally m Y i (w+1) = tally m Y i w + flag m (Y (i+w)) :=
  sum_range_succ _ _

theorem trim (v : u ≤ w) (p : tally m Y i w < u) :
    ∃ s < u, ∃ j ≤ s, u-tally m Y i w = debt m Y (i+j) (w-s) (u-s) := by
  induction u generalizing i w with
  | zero => omega
  | succ u ih =>
    cases w with
    | zero => omega
    | succ w =>
      by_cases b : level m (Y i) = 0
      · by_cases c : level m (Y (i+w)) = 0
        · refine ⟨0,Nat.succ_pos _,0,le_rfl,?_⟩
          simp [debt,b,c]
        have g : tally m Y i (w+1) = tally m Y i w + 1 := by
          rw [tally_last,flag,ite_eq_right c]
        obtain ⟨s,x,j,y,e⟩ := ih (i:=i) (w:=w) (by omega) (by omega)
        refine ⟨s+1,by omega,j,by omega,?_⟩
        rw [g,Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
        exact e
      have g : tally m Y i (w+1) = tally m Y (i+1) w + 1 := by
        rw [tally_first,flag,ite_eq_right b]
      obtain ⟨s,x,j,y,e⟩ := ih (i:=i+1) (w:=w) (by omega) (by omega)
      refine ⟨s+1,by omega,j+1,by omega,?_⟩
      rw [g,Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub,
        show i+(j+1)=i+1+j by omega]
      exact e

theorem pay (v : u ≤ w) (m : ℕ) (Y : ℕ → ℕ) (i : ℕ) :
    u ≤ tally m Y i w +
        ∑ s ∈ range u, ∑ j ∈ range (s+1), debt m Y (i+j) (w-s) (u-s) := by
  by_cases p : tally m Y i w < u
  · obtain ⟨s,x,j,y,e⟩ := trim v p
    apply Nat.sub_le_iff_le_add'.mp
    rw [e]
    refine le_trans ?_ (single_le_sum (f:=fun s =>
        ∑ j ∈ range (s+1), debt m Y (i+j) (w-s) (u-s))
        (fun _ _ => Nat.zero_le _) (mem_range.mpr x))
    exact single_le_sum (f:=fun j => debt m Y (i+j) (w-s) (u-s))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le y))
  exact (le_of_not_gt p).trans (Nat.le_add_right _ _)

theorem sum_deficit {α : Type*} (A : Finset α) (f : α → ℕ) (k c : ℕ)
    (p : ∀ h, (A.filter fun i => f i ≤ h).card ≤ c*(k+h).choose h) (u : ℕ) :
    ∑ i ∈ A, (u-f i) ≤ c*(k+u).choose (k+1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have g (i : α) (_ : i ∈ A) :
        u+1-f i = (u-f i) + (if f i ≤ u then 1 else 0) := by split <;> omega
    rw [sum_congr rfl g,sum_add_distrib,sum_boole,← Nat.add_assoc,
      Nat.choose_succ_succ',Nat.mul_add]
    simp only [Nat.cast_id]
    rw [Nat.choose_symm_of_eq_add (show k+u = k+u by rfl),Nat.add_comm (c*_) (c*_)]
    exact Nat.add_le_add ih (p u)

theorem bill_bound (A : Finset ℕ) (r : Run Y T)
    (v : ∀ k, m ≤ orbit step k (Y 0)) (p : 2^71 ≤ m) (q : m ≤ M)
    (z : 0 < w) (s : w ≤ 94) (a : Set.InjOn (fun i => Y (i+j)) A) (u : ℕ) :
    ∑ i ∈ A, debt m Y (i+j) w u ≤ bill M w u := by
  let S := A.filter fun i => level m (Y (i+j)) = 0 ∧ level m (Y (i+j+(w-1))) = 0
  let y := fun i k => Y (i+j+k)
  let t := fun i k => T (i+j+k)-T (i+j)
  have f (i : ℕ) : m ≤ Y i := by
    simpa only [(r.follow i).1] using v (T i+i)
  have g (i : ℕ) (hi : i ∈ S) : Block m (w-1) (y i) (t i) := by
    obtain ⟨_,b,d⟩ := mem_filter.mp hi
    refine ⟨r.shift (i+j),p,?_,by omega,?_,?_⟩
    · intro k
      unfold y
      rw [add_zero,← (r.follow (i+j)).1,← travel]
      exact v _
    · unfold y
      rw [add_zero]
      exact (low_iff (by omega) (f _)).mp b
    exact (low_iff (by omega) (f _)).mp d
  unfold debt bill
  rw [← sum_filter]
  apply sum_deficit S (fun i => tally m Y (i+j) w) _ _
  intro h
  refine packed (y:=y) (t:=t) q ?_ (fun i hi => g i (mem_filter.mp hi).1) ?_
  · simp only [y,add_zero]
    exact a.mono ((filter_subset _ _).trans (filter_subset _ _))
  intro i hi
  rw [Nat.sub_add_cancel z]
  exact (mem_filter.mp hi).2

end ConjectureLab.Collatz.Returns.Octave
