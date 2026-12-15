module

public import ConjectureLab.CollatzIncrementRecords
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A common inverse-correction limit at sublinear depth on every sequence of records
-/

@[expose] public section
namespace ConjectureLab.Collatz.Increments

open Finset Filter Partners Frontier Savings Spectrum DyadicMin
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ}

open InverseMass Periods

def deep (f : ℕ → ℕ) : Prop :=
  ∀ᶠ z in atTop, 13^20*z^19 ≤ (f z)^20

theorem deep_diagonal : deep id := by
  filter_upwards [eventually_ge_atTop (13^20)] with z l
  change 13^20*z^19 ≤ z^20
  rw [pow_succ' z 19]
  exact Nat.mul_le_mul_right _ l

theorem record_room (p : 0 < n) (a : InjectiveOrbit n) (h : RecordAt n i)
    (b : 13^20 * (orbit shortcut i n)^19 ≤ d^20) :
    13*i ≤ 12*d := by
  apply (Nat.pow_le_pow_iff_left (n:=20) (by decide)).mp
  rw [mul_pow,mul_pow]
  have g := Nat.mul_le_mul_left (13^20) (record_power p a h)
  rw [Nat.mul_left_comm] at g
  exact g.trans (Nat.mul_le_mul_left _ b)

theorem record_limit (p : 0 < n) (a : InjectiveOrbit n)
    {I : ℕ → ℕ} (l : Tendsto I atTop atTop)
    (r : ∀ᶠ j in atTop, RecordAt n (I j)) {f : ℕ → ℕ} (w : deep f) :
    Tendsto (fun j => relative n (I j) (f (orbit shortcut (I j) n)))
      atTop (nhds (summit n)) := by
  have s : Tendsto (fun i => orbit shortcut i n) atTop atTop :=
    tendsto_atTop.mpr fun B => eventually_atTop.mpr ((injectiveOrbit_iff_escape n).mp a B)
  apply surplus_limit p l
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [r,(s.comp l).eventually w,l.eventually (eventually_ge_atTop (12*k))]
    with j e b h
  have m := record_room p a e b
  have g := oddSteps_le (I j) n
  change 13*I j ≤ 12*f (orbit shortcut (I j) n) at m
  omega

theorem first_exit_limit (p : 0 < n) (a : InjectiveOrbit n) :
    ∃ I : ℕ → ℕ, (∀ B, Flux.Crossing B n (I B)) ∧
      ∀ f : ℕ → ℕ, deep f →
        Tendsto (fun B => relative n (I B) (f (orbit shortcut (I B) n)))
          atTop (nhds (summit n)) := by
  obtain ⟨I,l,h⟩ := records p a
  exact ⟨I,fun B => (h B).1,fun _ b => record_limit p a l
    (Eventually.of_forall fun j => (h j).2) b⟩

theorem diagonal_records (p : 0 < n) (a : InjectiveOrbit n) :
    ∃ I : ℕ → ℕ, (∀ B, Flux.Crossing B n (I B)) ∧
      Tendsto (fun B => diagonal (orbit shortcut (I B) n)) atTop (nhds (summit n)) := by
  obtain ⟨I,l,h⟩ := records p a
  refine ⟨I,fun B => (h B).1,?_⟩
  apply (record_limit p a l (Eventually.of_forall fun j => (h j).2) deep_diagonal).congr'
  exact (l.eventually (late_unit p)).mono fun _ u => (diag_eq u).symm

end
end ConjectureLab.Collatz.Increments
