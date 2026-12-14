module

public import ConjectureLab.CollatzTallyGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Using every phase of a separated reference lap

The potential values modulo the period visit each residue once.
Every input therefore lies in a sector ending at one of the scaled
reference endpoints.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {X : ℕ → ℕ} {p u i j m n : ℕ}

theorem shift_eq (eq : m%p=n%p) : m+p*(n/p)=n+p*(m/p) := by
  have := Nat.mod_add_div m p
  have := Nat.mod_add_div n p
  omega

theorem different (c : Base X p u) (li : i < p) (lj : j < p)
    (eq : potential X p (X i) % p = potential X p (X j) % p) : i = j := by
  have a := level c li.le
  have b := level c lj.le
  have e := shift_eq eq
  have z : (i*u) + p*(weight X j+potential X p (X i)/p) =
      (j*u) + p*(weight X i+potential X p (X j)/p) := by
    rw [Nat.mul_add,Nat.mul_add]
    omega
  have g : u*i ≡ u*j [MOD p] := by
    rw [Nat.mul_comm u i,Nat.mul_comm u j]
    unfold Nat.ModEq
    simpa only [Nat.add_mul_mod_self_left] using congrArg (fun v => v%p) z
  have h := Nat.ModEq.cancel_left_of_coprime c.coprime g
  unfold Nat.ModEq at h
  rwa [Nat.mod_eq_of_lt li,Nat.mod_eq_of_lt lj] at h

theorem sector (c : Base X p u) (v : ℕ) :
    ∃ i < p, ∃ a b, v + p*a = potential X p (X i) + p*b := by
  let f : Fin p → Fin p := fun i => ⟨_,Nat.mod_lt (potential X p (X i.val)) c.long⟩
  have inj : Function.Injective f := by
    intro i j eq
    exact Fin.ext (different c i.isLt j.isLt (congrArg Fin.val eq))
  obtain ⟨i,h⟩ := Finite.surjective_of_injective inj ⟨_,Nat.mod_lt v c.long⟩
  exact ⟨i,i.isLt,_,_,shift_eq (congrArg Fin.val h.symm)⟩

end
end Tally
end ConjectureLab.Collatz
