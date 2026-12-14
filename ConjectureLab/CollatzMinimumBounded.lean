module

public import ConjectureLab.CollatzMinimumDeadlines
public import ConjectureLab.CollatzHeads
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# After entry into a bounded set

If every positive start eventually visits the same finite interval,
all trajectories from the interval are bounded by a single number.
This gives a lower growth bound after the first visit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Minima

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def Basin (L : ℕ) := ∀ x : ℕ, 0 < x → ∃ i, orbit shortcut i x < L

theorem Basin.repeats (h : Basin L) : NoEscape := by
  intro x px a
  obtain ⟨t,g⟩ := (injectiveOrbit_iff_escape _).mp a L
  obtain ⟨i,e⟩ := h _ (shortcut_positive px t)
  rw [← shortcut_orbit_add] at e
  exact e.not_ge (g _ (Nat.le_add_right _ _))

def After (L B : ℕ) := ∀ y < L, 0 < y → ∀ i, orbit shortcut i y ≤ B

theorem Basin.uniform (h : Basin L) : ∃ B, 0 < B ∧ After L B := by
  have z (y : ℕ) : ∃ b : ℕ, 0 < y → ∀ i, orbit shortcut i y ≤ b := by
    rcases Nat.eq_zero_or_pos y with l|l
    · exact ⟨0,fun p => (p.ne l.symm).elim⟩
    obtain ⟨b,a⟩ := Choices.bounded_of_repeat (h.repeats y l)
    exact ⟨b,fun _ => a⟩
  choose b a using z
  exact ⟨(range L).sup b + 1,Nat.succ_pos _,fun y m p i =>
    (a _ p i).trans ((le_sup (f := b) (mem_range.mpr m)).trans (Nat.le_succ _))⟩

theorem after_entry (a : After L B) (p : 0 < x) (g : orbit shortcut t x < L)
    (l : t ≤ d) :
    log (level d x) + log (factor B) ≤ log (level (d+1) x) := by
  obtain ⟨i,y,r⟩ := read_exists p d
  have c := Frontier.path_to_odd p r.1 r.2
  have e : t ≤ i := l.trans (c.2.ge.trans (oddSteps_le _ _))
  have s := a _ g (shortcut_positive p t) (i-t)
  rw [← shortcut_orbit_add,Nat.add_sub_of_le e,c.1] at s
  have py := (shortcut_positive p i).trans_eq c.1
  rw [log_step p r]
  exact add_le_add_right
    (log_le_log (zero_lt_one.trans (factor_gt (py.trans_le s))) (factor_le py s)) _

theorem accumulated (a : After L B) (p : 0 < x) (g : orbit shortcut t x < L)
    (l : t ≤ d) (r : ℕ) :
    (r:ℝ)*log (factor B) ≤ log (level (d+r) x) := by
  induction r with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact log_nonneg ((normalized_ge _).trans (normalized_le p _))
  | succ r ih =>
    rw [← Nat.add_assoc,Nat.cast_add_one,add_mul,one_mul]
    exact (add_le_add_left ih _).trans (after_entry a p g (by omega))

theorem Hit.growth (w : Hit L k H) (a : After L B) (r : ℕ) :
    min (k*log 2) (r*log (factor B)) ≤ log (normalized (H+r)) := by
  obtain ⟨x,p,e⟩ := attained (H+r)
  rcases lt_or_ge x (2^k) with b|b
  · obtain ⟨t,u,g⟩ := w x b p
    have l := accumulated a p g u.le r
    rw [level,e] at l
    exact (min_le_right _ _).trans l
  have l := log_le_log (by positivity : 0 < (2:ℝ)^k)
    ((show (2:ℝ)^k ≤ x by exact_mod_cast b).trans (source_bound e))
  rw [log_pow] at l
  exact (min_le_left _ _).trans l

end
end Minima
end ConjectureLab.Collatz
