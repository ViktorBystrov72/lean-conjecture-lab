module

public import ConjectureLab.CollatzTritMarker
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computing ordinary time from the leading digits
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

def count (t x : ℕ) := ∑ i ∈ range t, bit (orbit shortcut i x)

theorem count_identity (p : 0 < x) (t : ℕ) :
    Nat.log 3 (orbit shortcut t x) + t = Nat.log 3 x + count t x + oddSteps t x := by
  induction t with
  | zero => simp [orbit,count,oddSteps]
  | succ t ih =>
    rw [shortcut_orbit_add t 1,oddSteps_add t 1,count,sum_range_succ]
    unfold count at ih
    have e := rank_step (shortcut_positive p t)
    change Nat.log 3 (shortcut (orbit shortcut t x)) + (t+1) = _
    simp only [oddSteps,Nat.zero_add]
    split <;> omega

def First (x s : ℕ) := mark (orbit shortcut s x) ∧ ∀ i < s, ¬mark (orbit shortcut i x)

theorem First.unique {a : ℕ} (h : First x s) (g : First x a) : s = a :=
  le_antisymm (le_of_not_gt (fun u => h.2 a u g.1)) (le_of_not_gt (fun u => g.2 s u h.1))

theorem last_three (c : Clock x t d) (a : x ≠ 1) (b : x ≠ 2) (g : x ≠ 4) :
    3 ≤ t ∧ orbit shortcut (t-3) x = 8 := by
  have h := c.path.1
  match t with
  | 0 => exact (a h).elim
  | 1 => exact (b (ends_even h)).elim
  | 2 =>
    have u := ends_even (y:=shortcut x) h
    exact (g (ends_four (by have := c.pos; omega) u)).elim
  | i+3 =>
    rw [shortcut_orbit_add] at h
    let y := orbit shortcut i x
    have q : 1 < shortcut y := by
      have v := c.before (by omega : i+1 < i+3)
      rw [shortcut_orbit_add] at v
      exact v
    have r := ends_four q (ends_even (y:=shortcut (shortcut y)) h)
    rw [Nat.add_sub_cancel]
    change 3 ≤ i+3 ∧ y = 8
    rw [shortcut] at r
    split at r <;> omega

theorem locate (c : Clock x t d) (a : x ≠ 1) (b : x ≠ 2) (g : x ≠ 4) :
    First x (t-3) := by
  obtain ⟨_,e⟩ := last_three c a b g
  refine ⟨(mark_iff (shortcut_positive c.pos _)).mpr (Or.inr e),?_⟩
  intro i l h
  rcases (mark_iff (shortcut_positive c.pos _)).mp h with u|u
  · have v := c.before (by omega : i+1 < t)
    rw [shortcut_orbit_add,u] at v
    exact (by decide : ¬1 < orbit shortcut 1 2) v
  have v := c.before (by omega : i+3 < t)
  rw [shortcut_orbit_add,u] at v
  exact (by decide : ¬1 < orbit shortcut 3 8) v

theorem clocks (p : 0 < x) (a : x ≠ 1) (b : x ≠ 2) (g : x ≠ 4) (w : First x s) :
    ∃ d, Clock x (s+3) d ∧ d+count s x+Nat.log 3 x = s+1 := by
  obtain ⟨t,d,c⟩ := exists_clock p ((reach_iff p).mpr ⟨s,w.1⟩)
  obtain ⟨l,e⟩ := last_three c a b g
  have u := w.unique (locate c a b g)
  have v : t=s+3 := by omega
  rw [← u] at e
  have r := count_identity p s
  rw [e,show Nat.log 3 8 = 1 by decide +kernel] at r
  have f := c.path.2
  rw [v,oddSteps_add,e,show oddSteps 3 8 = 0 by rfl] at f
  exact ⟨d,v ▸ c,by omega⟩

def ordinary (x s : ℕ) := 2*s+4-count s x-Nat.log 3 x

theorem decode {D : ℕ} (p : 0 < x) (a : x ≠ 1) (b : x ≠ 2) (g : x ≠ 4) :
    Arrival x D ↔ ∃ s, First x s ∧ ordinary x s = D := by
  rw [Arrival,first_iff p]
  constructor
  · rintro ⟨t,d,c,rfl⟩
    have w := locate c a b g
    obtain ⟨j,f,e⟩ := clocks p a b g w
    obtain ⟨_,_⟩ := c.unique f
    exact ⟨_,w,by unfold ordinary; omega⟩
  rintro ⟨s,w,rfl⟩
  obtain ⟨d,c,h⟩ := clocks p a b g w
  exact ⟨s+3,d,c,by unfold ordinary; omega⟩

end
end ConjectureLab.Collatz.LeadTrit
