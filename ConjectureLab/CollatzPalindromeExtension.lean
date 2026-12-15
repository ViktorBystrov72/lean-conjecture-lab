module

public import ConjectureLab.CollatzPalindromePhase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Producing an obstruction using only an initial string of halvings
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

open Partners ResidueBounds

theorem positive_error (p : 0 < x) : ∃ k, 0 < errorTerm k x := by
  obtain ⟨k,h⟩ := odd_clock p 1
  have g : 3*x < 2^k*orbit shortcut k x := by
    rw [← restore,h]
    change 3*x < grow x
    rw [grow,ite_eq_right p.ne']
    exact Nat.lt_add_of_pos_right (by positivity)
  have s := log_lt_log (by positivity : (0:ℝ) < 3*x)
    (show (3:ℝ)*x < 2^k*orbit shortcut k x by exact_mod_cast g)
  have a : (0:ℝ) < orbit shortcut k x := by exact_mod_cast shortcut_positive p k
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) a.ne',log_pow] at s
  refine ⟨k,?_⟩
  rw [Joint.error_gap,Periods.gap,h,Nat.cast_one]
  linarith only [s]

theorem late_head (e : InjectiveOrbit x) (z k : ℕ) :
    ∃ t ≥ k, ∃ b, orbit shortcut t x / 3^b = z := by
  obtain ⟨_,f⟩ := Itinerary.bounded_head z
  obtain ⟨B,h⟩ := f 0
  obtain ⟨j,a⟩ := (injectiveOrbit_iff_escape x).mp e B
  obtain ⟨t,_,b,_,g⟩ := h _ (a (j+k) (by omega))
  exact ⟨j+k+t,by omega,b,by rw [shortcut_orbit_add]; exact g⟩

/-- The extension and the forward segment can start arbitrarily far apart. -/
theorem crossing (p : 0 < x) (e : InjectiveOrbit x) (L : ℕ) :
    ∃ r ≥ L, ∃ t ≥ L, log 3 < drift (r+t) (2^r*x) := by
  obtain ⟨k,u⟩ := positive_error p
  obtain ⟨a,A,l,g,w⟩ := power_gap u
  obtain ⟨K,f⟩ := head_select A
  obtain ⟨i,v,b,h⟩ := f x p (K+L) (by omega)
  let r := K+L-i
  have q : 0 < 2^r*x := by positivity
  have j := high_phase (a:=a) q l g h
  obtain ⟨t,m,c,s⟩ := late_head e (3^a) (k+L)
  have y := low_phase (shortcut_positive p t) s
  refine ⟨r,by unfold r; omega,t,by omega,?_⟩
  rw [drift_eq q,error_step,shortcut_orbit_add,(halves r x).1]
  have z : errorTerm k x ≤ errorTerm t x := error_mono p (by omega : k ≤ t)
  linarith only [w,j,y,z,error_nonneg q r]

theorem extension (p : 0 < x) :
    ∃ r i q, Minimal q (orbit shortcut i (2^r*x)) := by
  by_cases a : InjectiveOrbit x
  · obtain ⟨r,_,t,_,v⟩ := crossing p a 0
    have l : 0 < 2^r*x := by positivity
    obtain ⟨i,q,_,h⟩ := (extraction (n:=r+t) l).mp
      ((obstruction l).mpr ⟨0,r+t,by omega,v.le⟩)
    exact ⟨r,i,q,h⟩
  exact ⟨0,by simpa using every_repeat p a⟩

end
end ConjectureLab.Collatz.Palindrome
