module

public import ConjectureLab.CollatzMidpointCounts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Translation by a complete lap

An actual lap translates the entire set of displacements.
In particular all its nonnegative multiples occur, even for
a start with a long initial transient.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

theorem back_mono (a : Back n t u) (l : t ≤ s) : Back n s u := by
  obtain ⟨x,h⟩ := a
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
  exact ⟨2^j*x,by rw [grow_scale,add_comm t,pow_add,mul_assoc]; exact h.scale _⟩

theorem between (a : Match n t u) (b : Match n s u) (l : t ≤ i) (r : i ≤ s) :
    Match n i u := ⟨b.1.down r,back_mono a.2 l⟩

theorem zero_iff : Match n t 0 ↔ Saves n t :=
  ⟨fun h => h.1,fun a => ⟨a,_,Same.refl _⟩⟩

theorem Isolated.primitive (a : Isolated n) : Primitive n :=
  fun h => (by have := (a 1 0 (zero_iff.mpr h)).1; omega)

theorem shifted_saves : Saves (2^p*n) (p+t) ↔ Saves n t :=
  ⟨fun ⟨d,h⟩ => ⟨d,h.unscale⟩,fun ⟨d,h⟩ => ⟨d,h.scale _⟩⟩

theorem lap_left (h : Same (orbit grow q n) (2^p*n)) :
    Saves (orbit grow (q+u) n) (p+t) ↔ Saves (orbit grow u n) t := by
  have l := h.iterate u
  rw [grow_scale] at l
  rw [grow_add,same_saves l,shifted_saves]

theorem lap_right (h : Same (orbit grow q n) (2^p*n)) :
    Back n (p+t) (q+u) ↔ Back n t u := by
  have l := h.scale t
  rw [← mul_assoc,← pow_add,add_comm t] at l
  constructor
  · rintro ⟨b,a⟩
    refine ⟨b,(same_iterate q _ _).mp ?_⟩
    rw [add_comm q,grow_add] at a
    rw [grow_scale]
    exact a.trans l.symm
  rintro ⟨b,a⟩
  refine ⟨b,?_⟩
  have c := a.iterate q
  rw [grow_scale] at c
  rw [add_comm q,grow_add]
  exact c.trans l

theorem lap_translate (h : Same (orbit grow q n) (2^p*n)) :
    Match n (p+t) (q+u) ↔ Match n t u := and_congr (lap_left h) (lap_right h)

theorem lap_translate_many (h : Same (orbit grow q n) (2^p*n)) (j : ℕ) :
    Match n (j*p+t) (j*q+u) ↔ Match n t u := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul,Nat.succ_mul,add_comm (j*p),add_comm (j*q),add_assoc,add_assoc q,
      lap_translate h,ih]

theorem multiples (h : Same (orbit grow q n) (2^p*n)) (j : ℕ) :
    Match n (j*p) (j*q) := by
  simpa using (lap_translate_many h j).mpr (origin n)

theorem escape_iff_bounded (pn : 0 < n) :
    InjectiveOrbit n ↔ ∃ B, ∀ t u, Match n t u → u ≤ B := by
  constructor
  · intro inj
    obtain ⟨B,h⟩ := ((finite pn inj).image Prod.snd).bddAbove
    exact ⟨B,fun t u a => h (show u ∈ Prod.snd '' shifts n from ⟨(t,u),a,rfl⟩)⟩
  rintro ⟨B,h⟩
  by_contra bad
  obtain ⟨p,q,_,l,f⟩ := (repetition pn).mp bad
  have b := h _ _ (multiples f (B+1))
  have g := Nat.mul_le_mul_left (B+1) l
  omega

theorem escape_iff_finite (pn : 0 < n) : InjectiveOrbit n ↔ (shifts n).Finite := by
  refine ⟨finite pn,fun a => (escape_iff_bounded pn).mpr ?_⟩
  obtain ⟨B,h⟩ := (a.image Prod.snd).bddAbove
  exact ⟨B,fun t u b => h (show u ∈ Prod.snd '' shifts n from ⟨(t,u),b,rfl⟩)⟩

end
end Midpoints
end ConjectureLab.Collatz
