module

public import ConjectureLab.CollatzQueryRange
public import ConjectureLab.CollatzHeads

/-!
# Reading a first-visit time from the block endpoints

A block never passes the first visit to 1. When the orbit gets there
the block length becomes zero, so extending the sum does not add laps.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Blocks

open Finset Partners ResidueBounds Delays

variable {x n i j k t d : ℕ}

def sample (x n : ℕ) := orbit nextValue n x

def elapsed (x n : ℕ) := ∑ i ∈ range n, width (sample x i)

def odds (x n : ℕ) := ∑ i ∈ range n, digits (sample x (i+1))

theorem sample_succ (x n : ℕ) : sample x (n+1) = nextValue (sample x n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (nextValue x)

theorem sample_pos (p : 0 < x) (n : ℕ) : 0 < sample x n := iterate_pos p n

theorem elapsed_succ (x n : ℕ) : elapsed x (n+1) = elapsed x n + width (sample x n) :=
  sum_range_succ _ _

theorem elapsed_mono (x : ℕ) : Monotone (elapsed x) :=
  monotone_nat_of_le_succ (fun n => by rw [elapsed_succ]; exact Nat.le_add_right _ _)

theorem follow (p : 0 < x) (n : ℕ) :
    Path (elapsed x n) (odds x n) x (sample x n) := by
  induction n with
  | zero => simp [Partners.Path,elapsed,odds,sample,orbit,oddSteps]
  | succ n ih =>
    rw [elapsed_succ,odds,sum_range_succ,sample_succ x n]
    exact ih.join (path (sample_pos p n))

theorem no_overshoot (c : Clock x t d) (n : ℕ) : elapsed x n ≤ t := by
  induction n with
  | zero => simp [elapsed]
  | succ n ih =>
    have h : orbit shortcut (t-elapsed x n) (sample x n) = 1 := by
      rw [← (follow c.pos n).1,← shortcut_orbit_add,Nat.add_sub_of_le ih,c.path.1]
    have l := Joint.lower_factor (sample x n) (t-elapsed x n)
    rw [h,mul_one] at l
    have e : width (sample x n) ≤ t-elapsed x n :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
        ((Nat.le_mul_of_pos_right _ (by positivity)).trans l)
    rw [elapsed_succ]
    omega

theorem hit (c : Clock x t d) : sample x n = 1 ↔ elapsed x n = t := by
  rw [← (follow c.pos n).1]
  refine ⟨fun h => (no_overshoot c n).eq_or_lt.resolve_right (fun u =>
    (c.before u).ne' h), fun e => ?_⟩
  rw [e,c.path.1]

theorem reaches (c : Clock x t d) (n : ℕ) : min n t ≤ elapsed x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [elapsed_succ]
    by_cases h : sample x n = 1
    · have := (hit c).mp h
      omega
    have a := sample_pos c.pos n
    have := width_pos (show 1 < sample x n by omega)
    omega

theorem at_one (p : 0 < x) (h : sample x n = 1) :
    Clock x (elapsed x n) (odds x n) := by
  obtain ⟨t,d,c⟩ := exists_clock p ((reachesOne_iff_shortcut _).mpr
    ⟨_,(follow p n).1.trans h⟩)
  have e := (hit c).mp h
  rw [← (follow p n).2,e,c.path.2]
  exact c

theorem depth (p : 0 < x) (h : sample x n = 1) :
    Arrival x (elapsed x n + odds x n) := (at_one p h).first.2

theorem reaches_iff (p : 0 < x) :
    ReachesOne step x ↔ ∃ n, sample x n = 1 := by
  refine ⟨fun h => ?_,fun ⟨n,h⟩ => ⟨_,(depth p h).1⟩⟩
  obtain ⟨t,d,c⟩ := exists_clock p h
  exact ⟨t,(hit c).mpr (le_antisymm (no_overshoot c t) (by simpa using reaches c t))⟩

theorem miss_large (p : 0 < x) (m : ¬ReachesOne step x) (n : ℕ) :
    16384 ≤ sample x n := by
  rw [← (follow p n).1]
  exact ResidueBounds.miss_large p m _

theorem strict (p : 0 < x) (m : ¬ReachesOne step x) : StrictMono (elapsed x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [elapsed_succ]
  exact Nat.lt_add_of_pos_right (width_pos ((by decide : 1 < 16384).trans_le
    (miss_large p m _)))

theorem escape_iff (p : 0 < x) : InjectiveOrbit x ↔ Function.Injective (sample x) := by
  constructor
  · intro e i j h
    apply (strict p (Joint.escapes_miss p e)).injective
    exact e ((follow p i).1.trans (h.trans (follow p j).1.symm))
  intro h
  by_contra rep
  obtain ⟨B,u⟩ := Choices.bounded_of_repeat rep
  have s : (range (B+2)).image (sample x) ⊆ range (B+1) := by
    intro y hy
    obtain ⟨n,_,rfl⟩ := mem_image.mp hy
    rw [mem_range,← (follow p n).1]
    exact Nat.lt_succ_of_le (u _)
  have a := card_le_card s
  rw [card_image_of_injective _ h,card_range,card_range] at a
  omega

theorem repeated_sample (p : 0 < x) (l : i < j) (h : sample x i = sample x j)
    (b : sample x i ≠ 1) :
    ¬ReachesOne step x ∧ 2 < sample x i ∧
    ∃ r, 0 < r ∧ orbit step r (sample x i) = sample x i := by
  have v := sample_pos p i
  have a := width_pos (show 1 < sample x i by omega)
  have z := elapsed_mono x l
  rw [elapsed_succ] at z
  have g : elapsed x i < elapsed x j := by omega
  have m : ¬ReachesOne step x := by
    intro r
    obtain ⟨t,d,c⟩ := exists_clock p r
    exact c.distinct g (no_overshoot c j) ((follow p i).1.trans (h.trans (follow p j).1.symm))
  have q := miss_large p m i
  refine ⟨m,by omega,(elapsed x j-elapsed x i)+oddSteps (elapsed x j-elapsed x i)
    (sample x i),by omega,?_⟩
  rw [Periods.expand,← (follow p i).1,← shortcut_orbit_add,Nat.add_sub_of_le g.le,
    (follow p j).1,(follow p i).1,h]

end Blocks
end ConjectureLab.Collatz
