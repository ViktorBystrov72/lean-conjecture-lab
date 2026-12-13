module

public import ConjectureLab.CollatzPositionExample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Patching higher ternary digits by earlier odd positions

A prefix can leave the previously chosen digits unchanged while
it sweeps a block of higher digits. The old ordered positions are
translated by the entire time of the prefix before they are chosen.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Patches
open Finset

noncomputable section

open Partners Savings
open Positions Frontier

variable {s t a b j l d m n w : ℕ}

/-- Concatenation in time order. The later odd positions increase
the weights of all earlier terms by a common power of three. -/
theorem append (p : Pattern s j m) (q : Pattern t d n) :
    Pattern (s+t) (j+d) (3^d*m+2^s*n) := by
  induction q with
  | nil t =>
    have later {r z u : ℕ} (h : Pattern s r z) (le : s ≤ u) : Pattern u r z := by
      cases h with
      | nil => exact Pattern.nil _
      | snoc f l => exact f.snoc (l.trans_le le)
    simpa using later p (show s ≤ s+t by omega)
  | @snoc k t d w _ h ih =>
    rw [← add_assoc j d 1,pow_succ]
    convert ih.snoc (Nat.add_lt_add_left h s) using 1
    ring

/-- A time-s prefix with j odd positions has a fixed residue
through precision a+j and covers all l further digits. -/
def Patch (a l j s : ℕ) : Prop :=
  ∃ b, ∀ z, ∃ m, Pattern s j m ∧ m ≡ b+3^(a+j)*z [MOD 3^(a+j+l)]

theorem Patch.cover (p : Patch a l j s) (hd : 0 < d) (q : Cover (a+j) d t) :
    Cover (a+l) (j+d) (s+t) := by
  obtain ⟨b,f⟩ := p
  intro v u
  obtain ⟨y,_,e⟩ := Routing.mod_solve (a+j+d) (2^s) (3^d*b) (Routing.pow32 _ _) v
  have m : 3 ∣ 3^(a+j+d) := dvd_pow_self _ (by omega)
  have g : ¬3 ∣ y := by
    intro hy
    exact u ((e.dvd_iff m).mp (dvd_add (dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _)
      (dvd_mul_of_dvd_right hy _)))
  obtain ⟨z,h,k⟩ := q y g
  obtain ⟨i,_,r⟩ := Positions.shift (((k.mul_left (2^s)).add_left (3^d*b)).trans e) l
  obtain ⟨w,c,off⟩ := f i
  refine ⟨_,append c h,?_⟩
  have x := (off.mul_left' (3^d)).add_right (2^s*z)
  rw [← pow_add,show d+(a+j+l)=(a+l)+(j+d) by omega] at x
  apply x.trans
  rw [← pow_add,show a+j+d+l=a+l+(j+d) by omega,pow_add 3 (a+j)] at r
  convert r using 1
  ring

end
end Patches
end ConjectureLab.Collatz
