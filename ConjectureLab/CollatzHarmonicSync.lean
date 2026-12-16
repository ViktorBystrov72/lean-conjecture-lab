module

public import ConjectureLab.CollatzHarmonicHorizon
import Mathlib.Tactic.Positivity

/-!
# A synchronous meeting test at a single depth

On escapes the finite factorization has already stabilized. On
repeating orbits we can transport equality backwards along cycles.
Both cases therefore use the same horizon.
-/

@[expose] public section
namespace ConjectureLab.Collatz.OddMass

noncomputable section

open Finset Partners Savings Periods Delays ResidueBounds Positions InverseMass

variable {x z t d X k i j : ℕ} {q : ℝ}

theorem Horizon.integer_escape (a : Horizon X k) (p : 0 < x) (l : x ≤ X) :
    InjectiveOrbit x ↔ orbit grow (5*k) x ≤ 3^(5*k)*(4*x) := by
  have h := positive p (5*k)
  rw [a.escape_iff p l,weight_eq,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast Iff.rfl

theorem Horizon.periodic (a : Horizon X k) (p : 0 < x) (l : x ≤ X)
    (m : ¬InjectiveOrbit x) (b : 5*k ≤ oddSteps t x) :
    orbit shortcut t x ∈ periodicPoints := by
  obtain ⟨r,s,u,h,e⟩ := a.repeat p l m b
  have f : orbit shortcut (s-r) (orbit shortcut r x) = orbit shortcut r x := by
    rw [← shortcut_orbit_add,Nat.add_sub_of_le u.le,e]
  rw [← Nat.add_sub_of_le (show r ≤ t by omega),shortcut_orbit_add]
  exact ⟨s-r,by omega,returns_after f _⟩

theorem meet_periodic (m : Together x z) (h : orbit shortcut t x ∈ periodicPoints)
    (g : orbit shortcut t z ∈ periodicPoints) : Meet t x z := by
  obtain ⟨s,r⟩ := m
  have f := r.advance t
  rw [Nat.add_comm] at f
  obtain ⟨e,b⟩ := f
  rw [shortcut_orbit_add,shortcut_orbit_add] at e
  have w := (periodic_track.iterate s).2 h g e
  rw [oddSteps_add,oddSteps_add,w] at b
  exact ⟨w,Nat.add_right_cancel b⟩

theorem Horizon.repeat_same (a : Horizon X k) (p : 0 < x) (r : 0 < z)
    (l : x ≤ X) (b : z ≤ X) (m : ¬InjectiveOrbit x) (n : ¬InjectiveOrbit z)
    (e : Same x z) : orbit grow (5*k) x = orbit grow (5*k) z := by
  obtain ⟨s,h⟩ := odd_clock p (5*k)
  obtain ⟨t,g⟩ := odd_clock r (5*k)
  let u := max s t
  have hs : 5*k ≤ oddSteps u x := h.ge.trans (oddSteps_mono (le_max_left _ _) _)
  have ht : 5*k ≤ oddSteps u z := g.ge.trans (oddSteps_mono (le_max_right _ _) _)
  obtain ⟨w,v⟩ := meet_periodic (e.together p) (a.periodic p l m hs) (a.periodic r b n ht)
  have c : oddSteps u x = 5*k := by
    rcases le_total s t with c|c
    · rw [v,show u = t from max_eq_right c,g]
    · rw [show u = s from max_eq_left c,h]
  have f : oddSteps u z = 5*k := v.symm.trans c
  have j := restore u x
  have i := restore u z
  rw [c,w] at j
  rw [f] at i
  exact j.trans i.symm

theorem Horizon.escaping_head (a : Horizon X k) (p : 0 < x) (l : x ≤ X)
    (e : InjectiveOrbit x) (f : Factor (5*k) x i j) : Head j :=
  a.head f ((floor_le p l).trans (escape_weight p e _))

/-- Synchronization at some depth is equivalent to equality at the
one chosen depth, including on hypothetical nontrivial cycles. -/
theorem Horizon.same_iff (a : Horizon X k) (p : 0 < x) (r : 0 < z)
    (l : x ≤ X) (b : z ≤ X) :
    Same x z ↔ orbit grow (5*k) x = orbit grow (5*k) z := by
  refine ⟨fun h => ?_,fun e => ⟨_,e⟩⟩
  have g : InjectiveOrbit x ↔ InjectiveOrbit z := by
    rw [← survival_positive_iff p,← survival_positive_iff r,h.weight p]
  by_cases e : InjectiveOrbit x
  · obtain ⟨i,u,f⟩ := factor_exists p (5*k)
    obtain ⟨j,v,m⟩ := factor_exists r (5*k)
    exact f.same_of_final m (a.escaping_head p l e f) (a.escaping_head r b (g.mp e) m) h
  exact a.repeat_same p r l b e (mt g.mpr e) h

/-- The input q yields at least one finite cut. Every passing cut
gives the same exact decisions for all starts in the indicated ranges. -/
theorem harmonic_horizon (p : 0 < X) (h : Approx X q) :
    (∃ k, Cut X q k) ∧ ∀ k, Cut X q k →
      (∀ x, 0 < x → x ≤ X → ∀ D,
        Arrival x D ↔ ∃ d < 5*k, D = slot x d+d ∧
          ∃ w, Pattern (slot x d-2) d w ∧ 3^d*x+w = 2^slot x d) ∧
      (∀ x y, 0 < x → x*y ≤ X →
        ((∃ t, orbit shortcut t x = y) ↔
          ∃ d < 5*k, ∃ t ≤ 2*d + Nat.log 2 X,
            ∃ w, Pattern t d w ∧ 3^d*x+w = 2^t*y)) ∧
      (∀ x, 0 < x → x ≤ X →
        (InjectiveOrbit x ↔ orbit grow (5*k) x ≤ 3^(5*k)*(4*x))) ∧
      (∀ x z, 0 < x → 0 < z → x ≤ X → z ≤ X →
        (Same x z ↔ orbit grow (5*k) x = orbit grow (5*k) z)) := by
  refine ⟨exists_cut p h,fun k c => ?_⟩
  have a := c.horizon p h
  exact ⟨fun _ v l _ => a.arrival_iff v l,fun _ _ v l => a.visit_iff v l,
    fun _ v l => a.integer_escape v l,fun _ _ v w l b => a.same_iff v w l b⟩

end

end ConjectureLab.Collatz.OddMass
