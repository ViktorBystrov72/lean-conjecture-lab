module

public import ConjectureLab.CollatzQuerySandwich
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Recovering a first visit by inspecting successive endpoints
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Query

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds Joint Delays

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def estimate (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => jump x (estimate x n)

def time (x n : ℕ) := slot x (estimate x n)

def value (x n : ℕ) := endpoint x (estimate x n)

theorem recurrence (x n : ℕ) : estimate x (n+1) = estimate x n + advance (value x n) := rfl

theorem estimate_mono (x : ℕ) : Monotone (estimate x) :=
  monotone_nat_of_le_succ (fun _ => jump_step _ _)

theorem value_pos (p : 0 < x) (n : ℕ) : 0 < value x n := shortcut_positive p _

theorem stable_iff (p : 0 < x) :
    estimate x (n+1) = estimate x n ↔ value x n = 1 := jump_self p

theorem estimate_le (c : Clock x t d) (n : ℕ) : estimate x n ≤ d := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨a,b⟩ := jump_before c ih
    exact a.trans b

theorem time_le (c : Clock x t d) (n : ℕ) : time x n ≤ t :=
  ((slot_strict c.pos).monotone (estimate_le c n)).trans_eq (slot_time c)

theorem estimate_hit (c : Clock x t d) : value x n = 1 ↔ estimate x n = d := by
  constructor
  · intro h
    apply (estimate_le c n).eq_or_lt.resolve_right
    intro e
    have l := (slot_strict c.pos e).trans_eq (slot_time c)
    exact (c.before l).ne' h
  intro h
  rw [value,endpoint,h,slot_time c,c.path.1]

theorem before_estimate (c : Clock x t d) (e : estimate x n < d) :
    estimate x n < estimate x (n+1) := by
  refine (estimate_mono x (Nat.le_succ n)).lt_of_ne ?_
  exact fun w => e.ne ((estimate_hit c).mp ((stable_iff c.pos).mp w.symm))

theorem lower (c : Clock x t d) (n : ℕ) : min n d ≤ estimate x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases (estimate_le c n).eq_or_lt with h|h
    · exact (min_le_right _ d).trans (h.symm.le.trans (estimate_mono x (Nat.le_succ n)))
    have := before_estimate c h
    omega

theorem recovered (c : Clock x t d) (h : d ≤ n) :
    estimate x n = d ∧ time x n = t ∧ value x n = 1 := by
  have e : estimate x n = d := le_antisymm (estimate_le c _)
    (by simpa only [min_eq_right h] using lower c n)
  exact ⟨e,by rw [time,e,slot_time c],(estimate_hit c).mpr e⟩

theorem recovered_clock (p : 0 < x) (h : value x n = 1) :
    Clock x (time x n) (estimate x n) := by
  obtain ⟨t,d,c⟩ := exists_clock p ((reachesOne_iff_shortcut x).mpr ⟨time x n,h⟩)
  rw [time,(estimate_hit c).mp h,slot_time c]
  exact c

theorem depth (p : 0 < x) (h : value x n = 1) :
    Arrival x (Nat.clog 2 (x*6^estimate x n)) := by
  have c := recovered_clock p h
  rw [integer_time c]
  exact c.first.2

theorem miss_step (p : 0 < x) (m : ¬ReachesOne step x) (n : ℕ) :
    estimate x n + 9 ≤ estimate x (n+1) := by
  rw [recurrence]
  exact Nat.add_le_add_left (advance_high (miss_large p m _)) _

theorem miss_lower (p : 0 < x) (m : ¬ReachesOne step x) (n : ℕ) : 9*n ≤ estimate x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (Nat.add_le_add_right ih _).trans (miss_step p m n)

theorem reaches_iff (p : 0 < x) :
    ReachesOne step x ↔ ∃ n, estimate x (n+1) = estimate x n := by
  constructor
  · intro h
    obtain ⟨t,d,c⟩ := exists_clock p h
    exact ⟨d,(stable_iff p).mpr (recovered c le_rfl).2.2⟩
  rintro ⟨n,h⟩
  exact (reachesOne_iff_shortcut _).mpr ⟨time x n,(stable_iff p).mp h⟩

theorem collatz_iff : CollatzConjecture ↔
    ∀ x : ℕ, 0 < x → ∃ n, value x n = 1 := by
  refine ⟨fun h x p => ?_,fun h x p => ?_⟩
  · obtain ⟨n,e⟩ := (reaches_iff p).mp (h x p)
    exact ⟨n,(stable_iff p).mp e⟩
  obtain ⟨n,e⟩ := h x p
  exact (reachesOne_iff_shortcut _).mpr ⟨time x n,e⟩

end
end Query
end ConjectureLab.Collatz
