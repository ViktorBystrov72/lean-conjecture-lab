module

public import ConjectureLab.CollatzSpectrumRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit stopping rule for the rows of an eventually periodic orbit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Spectrum

open Finset Filter Partners Frontier Savings
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open Periods

def OnCycle (n d : ℕ) : Prop :=
  ∃ k v, 0 < v ∧ v ∈ periodicPoints ∧ orbit grow d n = 2^k*v

theorem OnCycle.later (c : OnCycle n d) (h : d ≤ j) : OnCycle n j := by
  obtain ⟨k,v,p,a,e⟩ := c
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨t,rfl⟩ := odd_clock p r
  refine ⟨k+t,_,shortcut_positive p t,(periodic_track.iterate t).1 a,?_⟩
  rw [grow_add,e,grow_scale,restore,pow_add,mul_assoc]

theorem cycle_entry (pn : 0 < n) (r : ¬InjectiveOrbit n) : ∃ d, OnCycle n d := by
  obtain ⟨t,k,p,a⟩ := (repeated_iff_cycle n).mp r
  exact ⟨_,t,_,shortcut_positive pn t,⟨k,p,a⟩,restore t n⟩

theorem OnCycle.limit (c : OnCycle n j) (h : w ∈ row n B j) :
    orbit grow j n < 2*(B*3^j) := by
  obtain ⟨a,f,_⟩ := mem_row.mp h
  obtain ⟨k,v,p,b,e⟩ := c
  rw [e] at f ⊢
  exact (ratio_lt p b f).trans (by omega)

theorem OnCycle.bound (c : OnCycle n d) (e : 2*(B*3^d) ≤ orbit grow d n) :
    Bound n B (d-1) := by
  intro j w h
  by_contra! a
  have g : d ≤ j := by omega
  have lt := (c.later g).limit h
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [grow_add,pow_add] at lt
  have lo := (Nat.mul_le_mul_left (3^r) e).trans (grow_lower (orbit grow d n) r)
  linarith only [lo,lt]

theorem crosses (pn : 0 < n) (r : ¬InjectiveOrbit n) (B : ℕ) : Below n B := by
  by_contra f
  apply r
  refine (Partners.escape_iff_bounded pn).mpr ⟨B,(common_bounds n B).mpr ?_⟩
  intro t
  rw [← level_height,level,div_le_iff₀ (by positivity)]
  exact_mod_cast le_of_not_gt (fun a => f ⟨oddSteps t n,a⟩)

theorem periodic_bound (pn : 0 < n) (r : ¬InjectiveOrbit n) (B : ℕ) :
    ∃ D, Bound n B D := by
  obtain ⟨d,c⟩ := cycle_entry pn r
  obtain ⟨m,a⟩ := crosses pn r (2*B)
  rw [mul_assoc] at a
  have p := propagate (j := d+m) (b := 1) (by simpa only [one_mul] using a)
    (Nat.le_add_left m d)
  rw [one_mul] at p
  exact ⟨_,(c.later (Nat.le_add_right d m)).bound p.le⟩

end
end ConjectureLab.Collatz.Spectrum
