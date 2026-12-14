module

public import ConjectureLab.CollatzJointHigh
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A cyclic shift removes the endpoint losses
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Joint

noncomputable section

open Finset Filter Savings InverseMass Real ResidueBounds

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Periods

theorem lap_high (l : Lap x p) (m : 1 ∉ vertices x p) (i : ℕ) :
    16384 ≤ orbit shortcut i x := by
  apply miss_large l.pos _ i
  intro r
  obtain ⟨n,h⟩ := (reachesOne_iff_shortcut x).mp r
  exact m (h ▸ l.visit n)

theorem lap_shift (l : Lap x p) (m : 1 ∉ vertices x p)
    (h : y ∈ vertices x p) (k : ℕ) : 0 < shifted k y := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  refine (ResidueBounds.transport (x:=orbit shortcut i x) (t:=k) ?_).1
  intro j _
  rw [← shortcut_orbit_add]
  exact lt_of_lt_of_le (by decide : 2 < 16384) (lap_high l m _)

theorem lap_single (l : Lap x p) (m : 1 ∉ vertices x p) (h : 255 ≤ k)
    (g : ∀ y ∈ vertices x p, grade y ≤ k) (i : ℕ) :
    let v := orbit shortcut i x
    log (shifted k (shortcut v)) - log (Peaks.slope 1 v) - log (shifted k v) ≤ tax v := by
  dsimp only
  have a := l.visit i
  have b := lap_shift l m (l.after a) k
  have c : 2 < orbit shortcut i x := lt_of_lt_of_le (by decide : 2 < 16384) (lap_high l m i)
  have z := charge_ratio c b
  have u := log_le_log (shifted_pos c b)
    (show shifted (k+1) (orbit shortcut i x) ≤ shifted k (orbit shortcut i x)
      from sub_le_sub_left (offset_mono _ (Nat.le_succ _)) _)
  linarith only [z,u,debit_tax _ h (g _ a) (l.unit_three a)]

theorem lap_initial (l : Lap x p) (m : 1 ∉ vertices x p) (h : 255 ≤ k)
    (g : ∀ y ∈ vertices x p, grade y ≤ k) (t : ℕ) :
    log (shifted k (orbit shortcut t x)) - log (Peaks.slope t x) - log (shifted k x) ≤
      ∑ i ∈ range t, tax (orbit shortcut i x) := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    rw [sum_range_succ,shortcut_orbit_add,Peaks.slope_add,
      log_mul (Peaks.slope_pos _ _).ne' (Peaks.slope_pos _ _).ne']
    change log (shifted k (shortcut (orbit shortcut t x))) - _ - _ ≤ _
    linarith only [ih,lap_single l m h g t]

theorem lap_tax (l : Lap x p) (m : 1 ∉ vertices x p) :
    gap p (oddSteps p x) ≤ ∑ y ∈ vertices x p, tax y := by
  let k := 255+(vertices x p).sup grade
  have h : 255 ≤ k := Nat.le_add_right _ _
  have g (y : ℕ) (u : y ∈ vertices x p) : grade y ≤ k :=
    (le_sup (f:=grade) u).trans (Nat.le_add_left _ _)
  have a := lap_initial l m h g p
  rw [l.loop,Peaks.slope,InverseMass.gain,log_div (by positivity) (by positivity),
    log_pow,log_pow] at a
  rw [gap,vertices,sum_image l.simple]
  linarith only [a]

theorem short_lap (l : Lap x p) (h : 1 ∈ vertices x p) :
    p = 2 ∧ oddSteps p x = 1 := by
  have a := l.least h (by decide : 0 < 2) (by rfl)
  have b := l.long
  have u : orbit shortcut p 1 = 1 := by
    obtain ⟨i,_,e⟩ := mem_image.mp h
    rw [← e,returns_after l.loop]
  have e : p = 2 := by
    by_contra g
    rw [show p=1 by omega] at u
    exact (by decide : orbit shortcut 1 1 ≠ 1) u
  rw [← l.same_counts h,e]
  exact ⟨rfl,rfl⟩

end
end Joint
end ConjectureLab.Collatz
