module

public import ConjectureLab.CollatzGapThreshold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finishing a long separated prefix at a controlled extra odd count
-/

@[expose] public section
namespace ConjectureLab.Collatz.LongGap

open Partners Filter

noncomputable section

open Coalescence

variable {t a h g L x y i s : ℕ}

theorem same_count {j : ℕ} (e : x ≡ y [MOD 2^j]) :
    oddSteps j x = oddSteps j y := by
  have f (v : ℕ) : oddSteps j v = oddSteps j (v%2^j) :=
    (congrArg (oddSteps j) (Nat.div_add_mod v (2^j))).symm.trans (oddSteps_affine _ _ _)
  exact (f x).trans ((congrArg (oddSteps j) e).trans (f y).symm)

theorem separated_congr (p : oddSteps i x ≠ oddSteps i (x+1)) (l : i ≤ s)
    (e : y ≡ x [MOD 2^s]) : oddSteps i y ≠ oddSteps i (y+1) := by
  have b := e.of_dvd (pow_dvd_pow 2 l)
  rwa [same_count b,same_count (b.add_right _)]

theorem run_one (e : Meet s x (x+1)) : Fusion.Run s x 1 := by
  intro j l
  rcases (by omega : j=0 ∨ j=1) with rfl|rfl
  · exact ⟨rfl,rfl⟩
  exact e

theorem fuse_pair (w : RepeatGap L h g) (u : Path t (a+h) x i)
    (v : Path t a (x+1) y) (b : i+g=3^h*y) :
    ∃ z, Meet (t+(10*h+6)) (2^t*z+x) (2^t*z+(x+1)) := by
  have f := Nat.pow_le_pow_right (by decide : 0 < 2) w.length
  have r := Nat.le_mul_of_pos_left g (by omega : 0 < 2^L-3)
  have m := w.period
  have c : Fusion.Close h y i (2*3^h) := by unfold Fusion.Close; omega
  have s : 2*3^h < 2^(2*h+2) := by
    rw [pow_add,pow_mul]
    have := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) h
    have := Nat.pow_pos (n:=h) (show 0 < 3 by decide)
    omega
  have p : Fusion.Fuse (oddSteps t x) (oddSteps t (x+1))
      (orbit shortcut t x) (orbit shortcut t (x+1)) (10*h+6) := by
    rw [u.1,u.2,v.1,v.2]
    exact (Fusion.fuse a c le_rfl s).symm.later (by have := Fusion.cost_le h; omega)
  obtain ⟨z,_,q⟩ := p.original
  exact ⟨z,q⟩

theorem complete (w : RepeatGap L h g) (p : Pair t a h g) :
    ∃ x < 2^(t+(10*h+6)), Fusion.Run (t+(10*h+6)) x 1 ∧
      oddSteps (t+(10*h+6)) x ≤ a+11*h+6 ∧ oddSteps t x ≠ oddSteps t (x+1) := by
  obtain ⟨x,z,y,_,b,c,r⟩ := p
  obtain ⟨q,e⟩ := fuse_pair w b c r
  let X := 2^t*q+x
  let s := t+(10*h+6)
  have f : Fusion.Run s X 1 := run_one (by unfold X; rw [add_assoc]; exact e)
  have u : oddSteps t X = a+h := (oddSteps_affine _ _ _).trans b.2
  have j : oddSteps t (X+1) = a := by unfold X; rw [add_assoc,oddSteps_affine,c.2]
  have v := Nat.mod_modEq X (2^s)
  have l : t ≤ s := Nat.le_add_right _ _
  refine ⟨X%2^s,Nat.mod_lt _ (Nat.two_pow_pos _),f.congr v,?_,
    separated_congr (by have := w.positive; omega) l v⟩
  rw [same_count v]
  unfold s
  rw [oddSteps_add,u]
  have := oddSteps_le (10*h+6) (orbit shortcut t X)
  omega

end
end ConjectureLab.Collatz.LongGap
