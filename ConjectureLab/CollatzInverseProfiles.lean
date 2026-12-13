module

public import ConjectureLab.CollatzInverseShare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact shortest times in a moving frame

For an odd state after D odd inputs, fix an offset from D. The shortest
time at that shifted inverse depth eventually agrees with the exact
difference or sum of exponents on the primitive classes.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

variable {T Y : ℕ → ℕ}

/-- The two columns are elapsed shortcut time and the next odd input. -/
def Readings (n : ℕ) (T Y : ℕ → ℕ) := ∀ d, Read d n (T d) (Y d)

theorem readings (pos : 0 < n) : ∃ T Y, Readings n T Y := by
  choose T Y h using read_exists pos
  exact ⟨_,_,h⟩

theorem Readings.path (h : Readings n T Y) (pos : 0 < n) (d : ℕ) :
    Path (T d) d n (Y d) := Frontier.path_to_odd pos (h d).1 (h d).2

theorem Readings.unit (h : Readings n T Y) (u : ¬3 ∣ n) (d : ℕ) : ¬3 ∣ Y d := by
  rw [← (h.path (by omega) d).1]
  exact unit_orbit u _

theorem Readings.times (h : Readings n T Y) (pos : 0 < n) : Tendsto T atTop atTop := by
  have l (d) : d ≤ T d := (h.path pos d).2.ge.trans (oddSteps_le _ _)
  exact tendsto_atTop_mono l tendsto_id

theorem Readings.left_bound (h : Readings n T Y) (v : ¬3 ∣ n) (c : Core n i k x)
    (le : i ≤ d) :
    T d ≤ k+cost (d-i) (Y d) ∧ share (Y d) (d-i) ≤ survival x := by
  apply synced_price c.prim (h.unit v d)
  have e := c.eq.symm.iterate (d-i)
  rw [← grow_add,Nat.add_sub_of_le le,grow_scale,(h d).1] at e
  exact e

theorem Readings.left_exact (h : Readings n T Y) (v : ¬3 ∣ n) (c : Core n i k x) :
    ∀ᶠ d in atTop, i ≤ d ∧ T d = k+cost (d-i) (Y d) ∧
      share (Y d) (d-i) = survival x := by
  obtain ⟨D,b⟩ := persistent c.eq.symm
  refine eventually_atTop.mpr ⟨i+D,fun d l => ?_⟩
  have e := b (d-i) (by omega)
  rw [← grow_add,Nat.add_sub_of_le (by omega : i ≤ d),grow_scale,(h d).1] at e
  exact ⟨by omega,exact_price c.prim (h.unit v d) (h d).2 e⟩

theorem Readings.right_bound (h : Readings n T Y) (v : ¬3 ∣ n)
    (a : Core n 0 r z) (p : Primitive x) (c : Core x i k z) (d : ℕ) :
    T d + k ≤ r+cost (i+d) (Y d) ∧ share (Y d) (i+d) ≤ survival x := by
  apply synced_price p (h.unit v d)
  have e := c.eq.iterate d
  have f := a.eq.symm.iterate d
  rw [← grow_add,grow_scale] at e
  rw [← grow_add,zero_add,grow_scale,(h d).1] at f
  rw [pow_add,mul_comm (2^T d),mul_assoc]
  apply (e.scale r).trans
  rw [mul_left_comm]
  exact f.scale _

theorem Readings.right_exact (h : Readings n T Y) (v : ¬3 ∣ n)
    (a : Core n 0 r z) (p : Primitive x) (c : Core x i k z) :
    ∀ᶠ d in atTop, T d+k = r+cost (i+d) (Y d) ∧
      share (Y d) (i+d) = survival x := by
  obtain ⟨D,b⟩ := persistent c.eq
  obtain ⟨K,g⟩ := persistent a.eq.symm
  refine eventually_atTop.mpr ⟨D+K,fun d l => ?_⟩
  apply exact_price p (h.unit v d) (h d).2
  have e := b d (by omega)
  have f := g d (by omega)
  rw [← grow_add,grow_scale] at e
  rw [← grow_add,zero_add,grow_scale,(h d).1] at f
  rw [e,mul_left_comm,f,pow_add]
  ring

end
end InverseMass
end ConjectureLab.Collatz
