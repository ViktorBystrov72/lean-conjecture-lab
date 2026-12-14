module

public import ConjectureLab.CollatzABCThresholds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Conditional logarithmic lower bounds for entrances to odd runs

All limits here are specified integers. The prefix bound applies
to every fixed positive start, including bounded trajectories.
The uniform bounds apply to least periods and record returns.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ABC

noncomputable section

open Finset

variable {a b c x y z m n h k t u r s w v i j p q L D B H A Y R d g l e f : ℕ}

def bits (L : ℕ) : ℕ := max 20000 (Nat.log 2 (threshold 900 L 6 2)+1)

theorem ready (L : ℕ) : Ready L (bits L) :=
  ⟨le_max_left _ _,(Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le.trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))⟩

def startLimit (x : ℕ) : ℕ :=
  prefixLimit 1000 (max (bits (cutoff 900)) (Nat.log 2 (x+1)+1))

def lapLimit : ℕ := uniformLimit 1000 (bits (cutoff 900))

theorem LogInput.prefix_growth (S : LogInput) (px : 0 < x) (big : startLimit x < t) :
    t^3 < 2^valleys t x := by
  have r := S.bound (by decide : 3 ≤ 900)
  have hi := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x+1)).le.trans
    (Nat.pow_le_pow_right (by decide) (le_max_right (bits (cutoff 900)) _))
  exact r.prefix rate ((ready _).mono (le_max_left _ _)) px hi big

theorem LogInput.cycle_growth (S : LogInput) (a : Periods.Lap x p) (big : lapLimit < p) :
    p^3 < 2^valleys p x := by
  obtain ⟨s,sp,low⟩ := Sparse.lap_small a
  have r := S.bound (by decide : 3 ≤ 900)
  exact r.uniform rate (ready _) a.pos (Nat.add_zero p) sp.le low
    (by rw [pow_zero,one_mul,a.loop]) big

theorem LogInput.return_growth (S : LogInput) (a : Markers.Return p u x t r y)
    (b : Markers.Record p u) (big : lapLimit < p) :
    p^3 < 2^valleys t x := by
  obtain ⟨s,st,low⟩ := Sparse.return_small a b
  have f := S.bound (by decide : 3 ≤ 900)
  exact f.uniform rate (ready _) (by have := a.odd; omega) a.length st.le low
    (by rw [a.segment.1]; exact a.low.le) big

end
end ABC
end ConjectureLab.Collatz
