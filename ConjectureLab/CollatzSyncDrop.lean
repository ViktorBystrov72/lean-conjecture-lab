module

public import ConjectureLab.CollatzSyncWait
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two children cannot both retain a full congruence
-/

@[expose] public section
namespace ConjectureLab.Collatz.Synchronization

open Finset Partners Real
open scoped Classical

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c H : ℕ}

open Fusion (delay aligned break_match)

variable {P : Node}

theorem not_full (g : ¬P.mixed) (p : 0 < P.gap) (l : i ≤ 1) (r : j ≤ 1)
    (e : tick (3^P.a*i+P.x) = 0) (o : tick (3^P.a*j+P.x) = 1)
    (u : credit (P.child i)=delay P.gap)
    (v : credit (P.child j)=delay P.gap) : False := by
  have f := even_back (equal_tick g i l) e (wait_match g i l)
  have h := wait_match g j r
  have a : tick (3^(P.a+P.gap)*j+P.y) = 1 := (equal_tick g j r).symm.trans o
  rw [u] at f
  rw [v] at h
  have b := (aligned P.gap P.a P.x P.y (delay P.gap+1) j).mpr
    ((aligned _ _ _ _ _ _).mp f)
  obtain ⟨m,q⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [q] at b h a
  exact break_match (g := m) o a b h

theorem wait_drop (g : ¬P.mixed) (p : 0 < P.gap) :
    credit (P.child 0) + credit (P.child 1) + 1 ≤ 2*credit P := by
  obtain ⟨a,b⟩ := wait_le g p 0 (by decide)
  obtain ⟨c,d⟩ := wait_le g p 1 le_rfl
  by_contra! h
  have u := b (by omega)
  have v := d (by omega)
  have l := tick_zero P.x P.a
  have r := tick_one P.x P.a
  rcases (by omega : tick P.x = 0 ∨ tick P.x = 1) with e|e
  · exact not_full g p (by decide : 0 ≤ 1) le_rfl (by omega) (by omega) u v
  exact not_full g p le_rfl (by decide : 0 ≤ 1) (by omega) (by omega) v u

end
end ConjectureLab.Collatz.Synchronization
