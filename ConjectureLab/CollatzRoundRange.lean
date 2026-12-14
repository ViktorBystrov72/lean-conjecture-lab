module

public import ConjectureLab.CollatzRoundDrop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit deadline from a sequence of forced reductions
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

variable {x n : ℕ}

theorem deadline (p : 0 < x) (l : x < 3145728)
    (b : 6^n*(x-2) < 7^n*16382) : ∃ i ≤ 257*n+174, orbit shortcut i x = 1 := by
  induction n generalizing x with
  | zero =>
    simp only [pow_zero,one_mul] at b
    simpa using small_hits p (by omega)
  | succ n ih =>
    by_cases h : x < 16384
    · obtain ⟨i,k,e⟩ := small_hits p h
      exact ⟨i,by omega,e⟩
    obtain ⟨i,k,g⟩ := finite_drop (by omega : 2 < x) l
    let y := orbit shortcut i x
    have d : 7*(y-2) ≤ 6*(x-2) := by unfold y; omega
    have a : 6^n*(y-2) < 7^n*16382 := by
      apply Nat.lt_of_mul_lt_mul_left (a:=7)
      calc
        _ = 6^n*(7*(y-2)) := by ring
        _ ≤ 6^n*(6*(x-2)) := Nat.mul_le_mul_left _ d
        _ = 6^(n+1)*(x-2) := by ring
        _ < 7^(n+1)*16382 := b
        _ = 7*(7^n*16382) := by ring
    obtain ⟨j,u,v⟩ := ih (shortcut_positive p i) (by omega) a
    exact ⟨i+j,by omega,by rw [shortcut_orbit_add]; exact v⟩

theorem range_hit (p : 0 < x) (l : x < 3145728) :
    ∃ i ≤ 9169, orbit shortcut i x = 1 :=
  deadline (n:=35) p l ((Nat.mul_le_mul_left (6^35) (show x-2 ≤ 3145725 by omega)).trans_lt
    (by decide +kernel))

theorem misses {t : ℕ} (p : 0 < x) (h : ¬ReachesOne step x) :
    3145728 ≤ orbit shortcut t x := by
  by_contra! a
  obtain ⟨i,_,e⟩ := range_hit (shortcut_positive p t) a
  exact h ((reachesOne_iff_shortcut _).mpr ⟨t+i,by rwa [shortcut_orbit_add]⟩)

end
end ConjectureLab.Collatz.Rounding
