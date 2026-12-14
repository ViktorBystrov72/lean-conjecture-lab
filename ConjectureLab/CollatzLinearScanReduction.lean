module

public import ConjectureLab.CollatzLinearScanDiagnostic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# What a small diagnostic on an entire tail would imply

Above a tested index every cycle has an odd state below
the initial dyadic cutoff. If the tail starts at thirteen,
the existing finite descent result covers all such states.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace LinearScan

noncomputable section

open Finset Filter Partners Periods CycleRows OddMass Real

variable {x y z n j k t i d b : ℕ}
variable {a c p q r s u v w m L R : ℝ}
variable {B M H : ℕ} {S : Finset ℕ}
variable {δ K : ℝ}
variable {P m : ℕ}

theorem odd_floor (h : Lap n P) (l : 4 ≤ k) (a : Small k) :
    ∃ x ∈ odds n P, x < 2^k := by
  by_contra! b
  obtain ⟨j,e,g⟩ := choose_window h b
  exact (a j e).not_ge (cycle_test h g (l.trans e)).le

def Covered (k : ℕ) := ∀ n P : ℕ, Lap n P → ∃ x ∈ vertices n P, x < 2^k

theorem covered_reduction (a : NoEscape) (b : Covered k) :
    CollatzConjecture ↔ ∀ x < 2^k, 0 < x → ReachesOne step x := by
  refine ⟨fun f x _ p => f x p,?_⟩
  intro g n pos
  obtain ⟨i,r,pr,e⟩ := (repeated_iff_cycle n).mp (a n pos)
  let y := orbit shortcut i n
  have py : 0 < y := shortcut_positive pos i
  obtain ⟨P,u,c⟩ := InverseMass.has_circuit (show y ∈ periodicPoints from ⟨r,pr,e⟩)
  have h := (first_iff_lap y P).mp ⟨py,c.pos,c.path.1,c.least⟩
  obtain ⟨x,s,l⟩ := b y P h
  have reach := g x l (h.vertex_pos s)
  obtain ⟨j,_,t⟩ := mem_image.mp s
  exact reachesOne_of_shortcut_meeting (n := n) (m := x) (k := i+j) (l := 0)
    (by rw [shortcut_orbit_add]; exact t) reach

theorem reduced (l : 4 ≤ k) (a : Small k) :
    CollatzConjecture ↔ ∀ x < 2^k, 0 < x → ReachesOne step x := by
  apply covered_reduction a.no_escape
  intro n P h
  obtain ⟨x,m,b⟩ := odd_floor h l a
  exact ⟨x,(mem_filter.mp m).1,b⟩

theorem sufficient (a : Small 13) : CollatzConjecture :=
  (reduced (by decide) a).mpr fun _ h p => Tally.small_reaches p h

theorem obstruction (bad : ¬CollatzConjecture) :
    ∃ j ≥ 13, 1 ≤ 2^(195+15*j) * measured 12 j^16 := by
  by_contra! b
  exact bad (sufficient fun j h => by rw [diagnostic_eq]; exact b j h)

end
end LinearScan
end ConjectureLab.Collatz
