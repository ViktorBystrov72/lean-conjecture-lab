module

public import ConjectureLab.CollatzIncrementSamples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A short residue obstruction to four simultaneous optimal sources
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

theorem two_images (i : ℕ) :
    orbit grow 2 (16*i+2) = orbit grow 2 (16*i+3) := by
  change grow (grow (16*i+2)) = grow (grow (16*i+3))
  have half (x : ℕ) : grow (2*x) = 2*grow x := grow_scale 1 1 x
  have wide (x : ℕ) : grow (8*x) = 8*grow x := grow_scale 1 3 x
  rw [show 16*i+2=2*(8*i+1) by omega,half,
    grow_odd (by omega : (8*i+1)%2=1),grow_odd (by omega : (16*i+3)%2=1)]
  rw [show 2*(3*(8*i+1)+1)=8*(6*i+1) by omega,wide,grow_odd (by omega),
    show 3*(16*i+3)+1=2*(24*i+5) by omega,half,grow_odd (by omega)]
  omega

theorem two_drop (e : x%16 = 3) : Drop 2 x := by
  rw [show x = 16*(x/16)+3 by omega]
  apply (drop_iff (by omega : 0 < 16*(x/16)+3)).mpr
  exact ⟨0,16*(x/16)+2,by omega,by rw [pow_zero,one_mul,two_images]⟩

theorem early_exclusions (r : Retain d x) (l : 2 ≤ d) :
    x%8 ≠ 5 ∧ x%16 ≠ 3 := by
  have a := r.1
  refine ⟨fun e => ?_,fun e => r.2 ((two_drop e).later (by omega) l)⟩
  have h : Live 0 x := ⟨by omega,a,fun b => r.2 (b.later (by omega) (by omega))⟩
  apply short_first h
  rw [grow_odd (by omega)]
  omega

theorem triple_residue (a : Retain (d+2) x) (b : Retain (d+1) (3*x))
    (c : Retain d (9*x)) (l : 2 ≤ d) : x%16=9 := by
  have := a.1
  obtain ⟨a₁,a₂⟩ := early_exclusions a (by omega)
  obtain ⟨b₁,b₂⟩ := early_exclusions b (by omega)
  obtain ⟨c₁,c₂⟩ := early_exclusions c l
  have odd : x%16 = 1 ∨ x%16 = 7 ∨ x%16 = 9 ∨ x%16 = 11 ∨ x%16 = 15 := by
    have rem : x%16 = 2*((x/2)%8)+1 := by omega
    omega
  rcases odd with h | h | h | h | h <;> omega

theorem four_impossible (a : Retain (d+3) x) (b : Retain (d+2) (3*x))
    (c : Retain (d+1) (9*x)) (e : Retain d (27*x)) (l : 2 ≤ d) : False := by
  have r := triple_residue a b c (by omega)
  have f := (early_exclusions e l).2
  omega

end
end ConjectureLab.Collatz.Increments
