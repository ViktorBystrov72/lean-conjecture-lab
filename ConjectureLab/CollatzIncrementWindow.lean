module

public import ConjectureLab.CollatzIncrementCrests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite upper bound from a single window of inverse corrections
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

/-- All data in the test are diagonal values at targets at most (3B+1)/2. -/
structure Window (m B : ℕ) : Prop where
  wide : m ≤ B
  inside : ∀ z ≤ B, 2 < z → crest z → diagonal z ≤ 3/7
  edge : ∀ z, B < z → 2*z ≤ 3*B+1 → z%3=2 → diagonal z ≤ 1/(32*m+1)

theorem Window.bounded (h : Window m B) (q : 0 < x) (l : x ≤ m) (t : ℕ) :
    orbit shortcut t x ≤ B := by
  by_contra! e
  obtain ⟨z,a,b,u,f⟩ := cross_high q (l.trans h.wide) e
  have g : (32:ℝ)*x < 32*m+1 := by exact_mod_cast (by omega : 32*x < 32*m+1)
  exact (one_div_lt_one_div_of_lt (by positivity) g).not_ge (f.trans (h.edge z a b u))

theorem bounded_hits (q : 0 < x) (f : ∀ t, orbit shortcut t x ≤ B)
    (reject : ∀ ⦃z p N⦄, Top z p N → 2 < z → N ≤ B → False) : ReachesOne step x := by
  have bad : ¬InjectiveOrbit x := by
    intro a
    obtain ⟨t,e⟩ := ((tendsto_height a).eventually (eventually_gt_atTop B)).exists
    exact e.not_ge (f t)
  obtain ⟨i,k,r,a⟩ := (repeated_iff_cycle x).mp bad
  let z := orbit shortcut i x
  have u : z ∈ periodicPoints := ⟨k,r,a⟩
  have v : 0 < z := shortcut_positive q i
  have small : z ≤ 2 := by
    by_contra! b
    obtain ⟨p,N,c⟩ := top_exists u v
    have w : N ≤ B := by
      obtain ⟨j,_,e⟩ := mem_image.mp c.at_top
      rw [← e]
      exact (shortcut_orbit_add i j x) ▸ f (i+j)
    exact reject c b w
  apply reachesOne_of_shortcut_meeting (n:=x) (m:=z) (k:=i) (l:=0) rfl
  apply (reachesOne_iff_shortcut _).mpr
  rcases (by omega : z=1 ∨ z=2) with e|e
  · exact ⟨0,e⟩
  exact ⟨1,by rw [e]; rfl⟩

theorem Window.reaches (h : Window m B) (q : 0 < x) (l : x ≤ m) : ReachesOne step x :=
  bounded_hits q (h.bounded q l) fun _ _ _ c r w =>
    (c.flag r).not_ge (h.inside _ w (r.trans_le (c.bound _ c.lap.start)) c.residue)

theorem window_iff : CollatzConjecture ↔ ∀ m, ∃ B, Window m B := by
  constructor
  · intro c m
    obtain ⟨D,a⟩ := eventually_atTop.mp ((diag_limit c).eventually
      (gt_mem_nhds (by positivity : (0:ℝ) < 1/(32*m+1))))
    refine ⟨m+D,by omega,?_,fun z h _ _ => (a z (by omega)).le⟩
    intro z _ h _
    by_contra! e
    exact h.not_ge (known_only (diag_cycle e) (c z (by omega)))
  intro h n p
  obtain ⟨B,b⟩ := h n
  exact b.reaches p le_rfl

theorem diagonal_iff : CollatzConjecture ↔
    Tendsto diagonal atTop (nhds 0) ∧ ∀ z > 2, crest z → diagonal z ≤ 3/7 := by
  constructor
  · intro c
    exact ⟨diag_limit c,fun z l _ => le_of_not_gt fun e =>
      l.not_ge (known_only (diag_cycle e) (c z (by omega)))⟩
  rintro ⟨f,g⟩
  apply window_iff.mpr
  intro m
  obtain ⟨D,a⟩ := eventually_atTop.mp (f.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/(32*m+1))))
  exact ⟨m+D,by omega,fun z _ => g z,fun z h _ _ => (a z (by omega)).le⟩

end
end ConjectureLab.Collatz.Increments
