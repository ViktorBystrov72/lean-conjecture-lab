module

public import ConjectureLab.CollatzTritArrival
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two observations four shortcuts apart
-/

@[expose] public section
namespace ConjectureLab.Collatz.LeadTrit

open Filter Finset Delays Rounding

noncomputable section

variable {x y t d s i k m n : ℕ}

theorem no_adjacent (p : 0 < x) (b : bit x = 1) : bit (shortcut x) = 0 :=
  (from_two p b).1

theorem no_triple (p : 0 < x) (a : bit x = 0) (b : bit (shortcut x) = 0) :
    bit (shortcut (shortcut x)) = 1 := by
  have l := (place_bounds p).1
  have h := from_one (show 0 < shortcut x from shortcut_positive p 1) b
  apply two_iff.mpr
  rcases from_one p a with ⟨_,e,u⟩|⟨_,e,u⟩
  · have g : place x = 3*place (shortcut x) := by rw [place,u,pow_succ',place]
    rcases h with ⟨_,f,v⟩|⟨_,f,v⟩
    · have r : place (shortcut x) = 3*place (shortcut (shortcut x)) := by
        rw [place,v,pow_succ',place]
      omega
    have r : place (shortcut (shortcut x)) = place (shortcut x) := by rw [place,v,place]
    omega
  have g : place (shortcut x) = place x := by rw [place,u,place]
  rcases h with ⟨_,f,v⟩|⟨_,f,v⟩
  · have r : place (shortcut x) = 3*place (shortcut (shortcut x)) := by
      rw [place,v,pow_succ',place]
    omega
  have r : place (shortcut (shortcut x)) = place (shortcut x) := by rw [place,v,place]
  omega

/-- Both leading digits are two. The three middle digits are forced. -/
def test (x : ℕ) := bit x = 1 ∧ bit (orbit shortcut 4 x) = 1

theorem fill (p : 0 < x) : test x ↔ mark x := by
  refine ⟨fun ⟨a,b⟩ => ⟨a,?_,b⟩,fun ⟨a,_,b⟩ => ⟨a,b⟩⟩
  rcases bit_cases (shortcut (shortcut x)) with c|c
  · have r := no_triple (show 0 < shortcut x from shortcut_positive p 1) (no_adjacent p a) c
    have h : bit (orbit shortcut 4 x) = 0 :=
      no_adjacent (show 0 < shortcut (shortcut (shortcut x)) from shortcut_positive p 3) r
    omega
  exact c

theorem test_iff (p : 0 < x) : test x ↔ x = 2 ∨ x = 8 :=
  (fill p).trans (mark_iff p)

theorem observations (p : 0 < x) :
    ReachesOne step x ↔ ∃ s, bit (orbit shortcut s x) = 1 ∧ bit (orbit shortcut (s+4) x) = 1 := by
  rw [reach_iff p]
  apply exists_congr
  intro s
  rw [← fill (shortcut_positive p s),test,shortcut_orbit_add]

theorem two_digit_criterion : CollatzConjecture ↔
    ∀ x : ℕ, 0 < x → ∃ s,
      bit (orbit shortcut s x) = 1 ∧ bit (orbit shortcut (s+4) x) = 1 :=
  forall_congr' fun _ => forall_congr' fun p => observations p

end
end ConjectureLab.Collatz.LeadTrit
