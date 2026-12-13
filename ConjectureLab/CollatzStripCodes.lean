module

public import ConjectureLab.CollatzStripShape
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A unique integer code for each incoming path

A code (a,b,e) has e = 0 or 1. Read b leading odd steps followed by a
more steps. In the second case the first two of those a steps are even
then odd. The exponent of three in the test counts every odd step.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

structure Code where
  a : ℕ
  b : ℕ
  e : ℕ
  deriving DecidableEq, Repr

variable {c d : Code}

def Code.time (c : Code) := c.b+c.a
def Code.count (c : Code) := c.b+c.e
def Code.Valid (c : Code) (p u z : ℕ) : Prop :=
  c.e ≤ 1 ∧ 2*c.e ≤ c.a ∧ 2^c.a * excess p u z < 2^p ∧ 3^c.count ∣ 2^c.a*z+1
def Code.At (c : Code) (z x : ℕ) : Prop :=
  3^c.count * (x+1) = 2^c.b * (2^c.a*z+1)
def Code.value (c : Code) (z : ℕ) := 2^c.b * ((2^c.a*z+1)/3^c.count) - 1

theorem Code.At.divides (h : c.At z x) : 3^c.count ∣ 2^c.a*z+1 := by
  apply (((show Nat.Coprime 3 2 by decide).pow_left c.count).pow_right c.b).dvd_of_dvd_mul_left
  rw [← show _ = 2^c.b*(2^c.a*z+1) from h]
  exact dvd_mul_right _ _

theorem Code.Valid.at_value (h : c.Valid p u z) : c.At z (c.value z) := by
  have d := Nat.mul_div_cancel' h.2.2.2
  have pdiv : 0 < (2^c.a*z+1)/3^c.count := by
    by_contra! le
    rw [Nat.eq_zero_of_le_zero le,mul_zero] at d
    omega
  rw [At,value,Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) pdiv),mul_left_comm,d]

theorem Code.At.value_eq (h : c.At z x) (l : c.Valid p u z) : c.value z = x := by
  have e := l.at_value
  unfold At at h e
  exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) (e.trans h.symm))

theorem Code.Valid.trace (h : c.Valid p u z) (f : c.At z x) (g : Strip p u z) :
    Trail p u x c.time z ∧ oddSteps c.time x = c.count := by
  obtain ⟨a,b,e⟩ := c
  simp only [Valid,At,time,count] at h f ⊢
  rcases h.1.eq_or_lt with rfl|lt
  · obtain ⟨j,rfl⟩ : ∃ j, a=j+2 := ⟨a-2,by have := h.2.1; omega⟩
    have m := Fork.trace (show Fork j b z x from f) g h.2.2.1
    exact ⟨m.1,m.2.1⟩
  · have : e=0 := by omega
    subst e
    exact Run.line (show Run b x (2^a*z) from f) g h.2.2.1

theorem Trail.encode (h : Trail p u x t z) :
    ∃ c : Code, c.Valid p u z ∧ c.At z x ∧ c.time=t := by
  obtain ⟨a,b,⟨rfl,l,r⟩|⟨rfl,l,r⟩⟩ := h.shape
  · have f : (Code.mk a b 0).At z x := r
    exact ⟨⟨a,b,0⟩,⟨by simp,by simp,l,f.divides⟩,f,rfl⟩
  · have f : (Code.mk (a+2) b 1).At z x := r
    exact ⟨⟨a+2,b,1⟩,⟨by simp,by simp,l,f.divides⟩,f,rfl⟩

theorem Code.At.linear (h : c.At z x) :
    3^c.count * (x+1) = 2^c.time*z + 2^c.b := by
  rw [show _ = 2^c.b*(2^c.a*z+1) from h,time,pow_add]
  ring

theorem Code.same (h : c.Valid p u z) (f : c.At z x)
    (j : d.Valid p u z) (i : d.At z x) (g : Sink p u z) : c=d := by
  obtain ⟨a,b⟩ := h.trace f g.member
  obtain ⟨m,n⟩ := j.trace i g.member
  have t := (a.unique g m g).1
  rw [t,n] at b
  have e := f.linear
  rw [t,← b] at e
  have w : c.b = d.b :=
    Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.add_left_cancel (e.symm.trans i.linear))
  unfold time at t
  unfold count at b
  obtain ⟨_,_,_⟩ := c
  obtain ⟨_,_,_⟩ := d
  simp only at t b w
  congr <;> omega

end
end PrefixForest
end ConjectureLab.Collatz
