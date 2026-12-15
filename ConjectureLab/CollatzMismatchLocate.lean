module

public import ConjectureLab.CollatzMismatchSuffix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first obstruction and the unique minimal factor ending there
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem Break.prior (h : Break t x) (a : i+j < t) :
    drift j (orbit shortcut i x) < log 3 := by
  linarith only [(h.before (i+j) a).2,(h.before i (by omega)).1,drift_add i j x]

theorem Break.picked (h : Break t x) (g : Pick t k) :
    Palindrome.Minimal k (orbit shortcut (t-k) x) := by
  refine ⟨(h.suffix g.pos g.length).mpr g.low,?_⟩
  intro i j a b
  rw [← shortcut_orbit_add]
  have w := g.length
  rcases a.eq_or_lt with e|e
  · rcases Nat.eq_zero_or_pos j with rfl|l
    · simp [drift,count]; exact log_pos (by norm_num)
    rw [show t-k+i=t-j by omega]
    exact lt_of_not_ge fun z =>
      (g.earlier j l b).not_ge ((h.suffix l (by omega)).mp z)
  exact h.prior (by omega)

theorem Break.locate (h : Break t x) (l : i+k ≤ t) :
    Palindrome.Minimal k (orbit shortcut i x) ↔ i+k=t ∧ Pick t k := by
  constructor
  · intro a
    have e := l.eq_or_lt.resolve_right (fun b => (h.prior b).not_ge a.high)
    have g := a.record.1
    refine ⟨e,g,by omega,(h.suffix g (by omega)).mp ?_,?_⟩
    · rw [show t-k=i by omega]
      exact a.high
    intro j b r
    have v := a.short (k-j) j (by omega) r
    rw [← shortcut_orbit_add,show i+(k-j)=t-j by omega] at v
    exact lt_of_not_ge fun z => v.not_ge ((h.suffix b (by omega)).mpr z)
  rintro ⟨e,g⟩
  rw [show i=t-k by omega]
  exact h.picked g

theorem Break.first_narrow (h : Break t x) (p : 0 < x) :
    ¬Broad (t-1) x ∧ ∀ n, n+1 < t → Broad n x := by
  have := h.pos
  exact ⟨(obstruction p).mpr ⟨0,t,by omega,h.high⟩,fun n l =>
    (broad_criterion p).mpr fun _ _ a => h.prior (a.trans_lt l)⟩

end
end ConjectureLab.Collatz.Mismatch
