module

public import ConjectureLab.CollatzPeakSlopes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Selecting a single source of largest slope

The allowed set of sources may be infinite. When the target itself
is allowed, it suffices to consider first arrivals from sources no
larger than the target. Ties go to the least source.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Peaks

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints Periods

variable {S : Set ℕ}

structure Peak (S : Set ℕ) (y x t : ℕ) : Prop where
  allowed : x ∈ S
  hit : orbit shortcut t x = y
  upper : ∀ ⦃z i⦄, z ∈ S → orbit shortcut i z = y → slope i z ≤ slope t x

structure Winner (S : Set ℕ) (y x t : ℕ) : Prop extends Peak S y x t where
  least : ∀ ⦃z i⦄, z ∈ S → orbit shortcut i z = y → slope i z = slope t x → x ≤ z

theorem Peak.one (a : Peak S y x t) (hy : y ∈ S) : 1 ≤ slope t x := by
  simpa using a.upper hy (show orbit shortcut 0 y = y from rfl)

theorem Peak.first (a : Peak S y x t) (py : 0 < y) : First y t x := by
  exact ⟨a.hit,fun _ l e => (later_lt py e a.hit l).not_ge (a.upper a.allowed e)⟩

theorem Peak.equal (a : Peak S y x t) (b : Peak S y z i) :
    slope t x = slope i z :=
  (b.upper a.allowed a.hit).antisymm (a.upper b.allowed b.hit)

theorem Peak.labels (a : Peak S y x t) (b : Peak S y z i) :
    t = i ∧ oddSteps t x = oddSteps i z := gain_eq (a.equal b)

theorem Winner.unique (a : Winner S y x t) (b : Winner S y z i) : x = z ∧ t = i :=
  ⟨(a.least b.allowed b.hit (b.equal a.toPeak)).antisymm
    (b.least a.allowed a.hit (a.equal b.toPeak)),(a.labels b.toPeak).1⟩

theorem peak_exists (py : 0 < y) (hy : y ∈ S) : ∃ x t, Peak S y x t := by
  classical
  let A := (range (y+1)).filter fun n => n ∈ S ∧ ∃ i, orbit shortcut i n = y
  have hy' : y ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),hy,0,rfl⟩
  have first (n : ℕ) : ∃ i, n ∈ A → First y i n := by
    by_cases a : n ∈ A
    · obtain ⟨i,h⟩ := first_exists (mem_filter.mp a).2.2
      exact ⟨i,fun _ => h⟩
    exact ⟨0,fun m => (a m).elim⟩
  choose f hf using first
  obtain ⟨x,hx,maxi⟩ := exists_max_image A (fun n => slope (f n) n) ⟨y,hy'⟩
  refine ⟨x,f x,(mem_filter.mp hx).2.1,(hf x hx).1,?_⟩
  intro z i hz az
  rcases le_total 1 (slope i z) with h | h
  · have a : z ∈ A := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      (small_source az h)),hz,i,az⟩
    exact (first_max py (hf _ a) az).trans (maxi _ a)
  apply h.trans
  rw [← slope_zero y]
  exact (first_max py (hf _ hy') rfl).trans (maxi _ hy')

theorem winner_exists (py : 0 < y) (hy : y ∈ S) : ∃ x t, Winner S y x t := by
  classical
  have h := peak_exists py hy
  obtain ⟨i,p⟩ := Nat.find_spec h
  refine ⟨_,_,p,?_⟩
  intro z j hz e s
  exact Nat.find_min' h ⟨j,hz,e,fun _ _ a b => (p.upper a b).trans_eq s.symm⟩

end
end Peaks
end ConjectureLab.Collatz
