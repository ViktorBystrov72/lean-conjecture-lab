module

public import ConjectureLab.CollatzInverseDecay
public import ConjectureLab.CollatzTallySection
public import ConjectureLab.CollatzOrdinaryPeriods
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Decay plus a finite test for the ordinary conjecture

Uniform decay bounds all cycles but does not name the remaining
ones. An upper bound below two from a specified cutoff onward
reduces the extra cycle check to a finite rectangle.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

/-- Finite rectangle for the shortcut map. -/
def Rectangle (M : ℕ) : Prop :=
  ∀ y < M, 2 < y → ∀ p ≤ M, 0 < p → orbit shortcut p y ≠ y

theorem known_only (per : y ∈ Periods.periodicPoints)
    (one : ReachesOne step y) : y ≤ 2 := by
  obtain ⟨k,h⟩ := (reachesOne_iff_shortcut y).mp one
  obtain ⟨p,hp,c⟩ := per
  have b := Tally.past_one h (Nat.le_mul_of_pos_left k hp)
  rwa [Periods.returns_mul c] at b

theorem Circuit.period_bound (c : Circuit y p u) (pos : 0 < y)
    (h : ∀ z ≥ m, ¬3 ∣ z → ratio z < 2) : p ≤ m := by
  have loop := (Periods.first_iff_lap y p).mp ⟨pos,c.pos,c.path.1,c.least⟩
  have sub : Periods.vertices y p ⊆ range m := by
    intro z hz
    have per := loop.sub hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact mem_range.mpr (bounded_cycles m h (shortcut_positive pos i) per)
  have le := card_le_card sub
  rwa [Periods.vertices,card_image_of_injOn loop.simple,card_range,card_range] at le

theorem collatz_iff_mass : CollatzConjecture ↔
    Decay (fun _ => True) ∧
    ∃ M : ℕ, (∀ y ≥ M, ¬3 ∣ y → ratio y < 2) ∧ Rectangle M := by
  constructor
  · intro all
    have no : NoEscape := by
      intro n pos inj
      obtain ⟨k,e⟩ := (reachesOne_iff_shortcut n).mp (all n pos)
      have h : orbit shortcut 2 1 = 1 := by decide
      exact off_cycle (inj.tail k) (by rw [e]; exact ⟨2,by decide,h⟩)
    have decay := decay_iff.mpr ⟨no,3,by
      intro y hy
      rcases Nat.eq_zero_or_pos y with rfl|pos
      · decide
      exact Nat.lt_succ_of_le (known_only hy (all y pos))⟩
    obtain ⟨M,h⟩ := decay 2 (by norm_num)
    refine ⟨decay,M,fun y l v => h y l v trivial,fun y _ large p _ hp e => ?_⟩
    exact large.not_ge (known_only ⟨p,hp,e⟩ (all y (by omega)))
  · rintro ⟨decay,M,h,rect⟩ n pos
    have no := (decay_iff.mp decay).1
    obtain ⟨i,k,hk,e⟩ := (repeated_iff_cycle n).mp (no n pos)
    let y := orbit shortcut i n
    have per : y ∈ Periods.periodicPoints := ⟨k,hk,e⟩
    have py : 0 < y := shortcut_positive pos i
    obtain ⟨p,u,c⟩ := has_circuit per
    have small : y ≤ 2 := le_of_not_gt fun l =>
      rect y (bounded_cycles M h py per) l p (c.period_bound py h) c.pos c.path.1
    apply reachesOne_of_shortcut_meeting (n := n) (m := y) (k := i) (l := 0) rfl
    apply (reachesOne_iff_shortcut _).mpr
    rcases (by omega : y=1 ∨ y=2) with a|a
    · exact ⟨0,a⟩
    · exact ⟨1,by rw [a]; rfl⟩

end
end InverseMass
end ConjectureLab.Collatz
