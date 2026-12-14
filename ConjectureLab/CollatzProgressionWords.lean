module

public import ConjectureLab.CollatzProgressionLifts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Ordering the digits while lifting the ternary precision

For each additional odd position the modulus in the path test
acquires a factor of three. Adjust the last digit first. After
dividing out that factor, the remaining digits satisfy the same
problem at depth one less.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M p d j m t x y v b : ℕ}

/-- A common time at odd depth d for all offsets modulo M times
the ternary multiplier in the path equation. -/
def Spans (M d t : ℕ) : Prop :=
  ∀ v, ¬3 ∣ v → ∃ w, Pattern t d w ∧ w ≡ v [MOD M*3^d]

theorem Turn.two (h : Turn M p) : 2 ≤ p := by
  have t : 2^p ≡ 1 [MOD 3] := h.returns.of_dvd h.base
  have u := h.step
  by_contra! q
  rw [show p=1 by omega] at t
  exact (by decide : ¬ (2:ℕ)^1 ≡ 1 [MOD 3]) t

theorem Rough.order (q : Rough d x) (h : Turn M p) (e : x ≡ y [MOD M]) :
    ∃ w, Pattern (4*p*d) d w ∧ w ≡ y [MOD M*3^d] := by
  induction q generalizing y with
  | nil =>
    refine ⟨0,.nil _,?_⟩
    simpa using e
  | @snoc d x r q l ih =>
    obtain ⟨k,a,b,f⟩ := h.place h.two r l e d
    obtain ⟨i,_,u⟩ := Positions.shift f d
    obtain ⟨w,g,v⟩ := ih (y := x+M*i) (Nat.add_mul_mod_self_left _ _ _).symm
    refine ⟨_,(g.later a).snoc b,?_⟩
    have c := (v.mul_left' 3).add_right (2^k)
    rw [pow_succ,← mul_assoc]
    rw [show 3*(M*3^d)=M*3^d*3 by ring] at c
    apply c.trans
    convert u using 1 <;> ring

theorem Turn.spans (h : Turn M p) (pos : 0<M) (l : M ≤ 3^d) :
    Spans M d (4*p*d) := by
  intro v u
  obtain ⟨x,q,e⟩ := rough_mod pos h.base l u
  exact q.order h e

theorem Spans.divide (q : Spans M d t) (l : m ∣ M) : Spans m d t := by
  intro v u
  obtain ⟨w,g,e⟩ := q v u
  exact ⟨w,g,e.of_dvd (mul_dvd_mul_right l _)⟩

theorem Spans.later (q : Spans M d t) (l : t ≤ j) : Spans M d j := by
  intro v u
  obtain ⟨w,g,e⟩ := q v u
  exact ⟨w,g.later l,e⟩

theorem odd_spans (u : ¬2 ∣ m) (size : 3*m*m ≤ 3^d) :
    Spans m d (8*m*d) := by
  obtain ⟨p,e,l,w,h⟩ := stride u
  have pm : 0<m := by omega
  have a := h.spans (by positivity) ((Nat.mul_le_mul_left m w).trans
    (by rw [show m*(3*m)=3*m*m by ring]; exact size))
  exact (a.divide (dvd_mul_right _ _)).later (Nat.mul_le_mul_right _ (by omega))

theorem odd_budget (u : ¬2 ∣ m) (size : m ≤ 3^j) :
    Spans m (2*j+1) (8*m*(2*j+1)) := by
  apply odd_spans u
  rw [pow_succ',mul_comm 2 j,pow_mul,pow_two,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul size size)

end
end Progressions
end ConjectureLab.Collatz
