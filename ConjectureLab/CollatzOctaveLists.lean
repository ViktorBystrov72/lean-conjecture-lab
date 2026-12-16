module

public import ConjectureLab.CollatzOctaveOrder
public import ConjectureLab.CollatzOctaveProfiles
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Legal level lists for a block with a known terminal rank

The two endpoint levels are zero. The interior list is charged only
for the first L-1 allowed increases. Its budget is the number of high
entries, and the sum of allowed increases is bounded on the grid.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Octave

open Finset

def slice (f : ℕ → ℕ) (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 => f i :: slice f (i+1) k

def permit (J : ℕ → ℕ) (i : ℕ) := J (i+1)-J i-1

def interior (m l : ℕ) (Y : ℕ → ℕ) :=
  slice (fun i => level m (Y i)) 1 (l-1)

def schedule (m l : ℕ) (Y T : ℕ → ℕ) :=
  slice (permit (row m Y T)) 0 (l-1)

def slots (l : ℕ) := (389*(l-1)+664)/665

def flag (m y : ℕ) := if level m y = 0 then 0 else 1

def count (m : ℕ) (Y : ℕ → ℕ) (k : ℕ) :=
  ∑ i ∈ range k, flag m (Y i)

variable {m h k i j l : ℕ} {Y T Z U : ℕ → ℕ}

theorem slice_eq {f g : ℕ → ℕ} :
    slice f i k = slice g i k ↔ ∀ j < k, f (i+j) = g (i+j) := by
  induction k generalizing i with
  | zero => simp [slice]
  | succ k ih =>
    rw [slice,slice,List.cons.injEq,ih]
    constructor
    · rintro ⟨e,q⟩ (_|j) t
      · simpa using e
      simpa only [show i+(j+1)=i+1+j by omega] using q j (by omega)
    intro t
    refine ⟨by simpa using t 0 (Nat.succ_pos _),fun j p => ?_⟩
    simpa only [show i+(j+1)=i+1+j by omega] using t (j+1) (by omega)

theorem slice_count (m : ℕ) (Y : ℕ → ℕ) (i k : ℕ) :
    highs (slice (fun j => level m (Y j)) i k) =
      ∑ j ∈ range k, flag m (Y (i+j)) := by
  induction k generalizing i with
  | zero => simp [slice,highs]
  | succ k ih =>
    rw [slice,highs,ih,sum_range_succ',add_comm]
    simp only [flag,add_zero,Nat.add_assoc,Nat.add_comm 1]

namespace Block

variable (a : Block m l Y T) (b : Block m l Z U)
include a

theorem slice_legal (v : i+k ≤ l) :
    slice (fun j => level m (Y j)) (i+1) k ∈
      profiles (level m (Y i)) (slice (permit (row m Y T)) i k) ∧
    (slice (permit (row m Y T)) i k).sum + row m Y T i + k =
      row m Y T (i+k) := by
  induction k generalizing i with
  | zero => simp [slice,profiles]
  | succ k ih =>
    obtain ⟨p,q⟩ := ih (i:=i+1) (by omega)
    have r := (a.rises (i:=i) (by omega)).1
    have t : T i < T (i+1) := a.run.inc (Nat.lt_succ_self i)
    rw [slice,slice,mem_profiles,List.sum_cons,show i+(k+1) = i+1+k by omega]
    refine ⟨⟨?_,p⟩,?_⟩
    · unfold permit row
      omega
    unfold permit at *
    omega

theorem level_list (q : count m Y (l+1) ≤ h) :
    interior m l Y ∈ sparse 0 h (schedule m l Y T) := by
  refine mem_filter.mpr ⟨?_,?_⟩
  · have v := (a.slice_legal (i:=0) (k:=l-1) (by omega)).1
    rw [a.start] at v
    exact v
  unfold interior
  rw [slice_count]
  unfold count at q
  rw [sum_range_succ'] at q
  have t : ∑ j ∈ range (l-1), flag m (Y (1+j)) ≤
      ∑ j ∈ range l, flag m (Y (j+1)) := by
    simp only [Nat.add_comm 1]
    exact sum_le_sum_of_subset (range_mono (Nat.sub_le l 1))
  omega

theorem slot_bound : (schedule m l Y T).sum ≤ slots l := by
  have v := (a.slice_legal (i:=0) (k:=l-1) (by omega)).2
  have t := a.grid (Nat.zero_le _) (Nat.sub_le l 1)
  rw [a.origin,zero_add] at v
  rw [a.origin] at t
  unfold slots schedule
  omega

include b in
theorem same_permits (p : rank m l Y T = rank m l Z U) :
    schedule m l Y T = schedule m l Z U := by
  apply slice_eq.mpr
  intro j u
  unfold permit
  rw [a.same_schedule b p _ (by omega),a.same_schedule b p (0+j) (by omega)]

include b in
theorem same_times (p : rank m l Y T = rank m l Z U)
    (q : interior m l Y = interior m l Z) : ∀ i ≤ l, T i = U i := by
  intro i u
  have e : level m (Y i) = level m (Z i) := by
    by_cases g : i = 0
    · rw [g,a.start,b.start]
    by_cases f : i = l
    · rw [f,a.finish,b.finish]
    have w := slice_eq.mp q (i-1) (by omega)
    rwa [show 1+(i-1) = i by omega] at w
  have t := a.same_schedule b p i u
  unfold row at t
  omega

end Block
end ConjectureLab.Collatz.Returns.Octave
