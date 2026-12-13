module

public import ConjectureLab.CollatzSparseShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Powers of a short parity pattern

A copy starts at each nonnegative multiple of the pattern length
before the end of the segment. A single translation works for every
copy, regardless of how many are concatenated.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}

open Bernstein

def Power (x p n : ℕ) : Prop :=
  ∀ j < n, ∀ i < p, itinerary x i = itinerary (orbit shortcut (p*j) x) i

def Block (l x t : ℕ) : Prop :=
  ∃ p n, 0 < p ∧ p ≤ l ∧ 0 < n ∧ t = p*n ∧ Power x p n

theorem Power.translated_at {A : ℕ} (e : Power x p n)
    (c : ((3:ℤ)^oddSteps p x - 2^p)*a = A * intercept x p) :
    (2:ℤ)^(p*n) * (↑(A * orbit shortcut (p*n) x : ℕ)+a) =
      3^(oddSteps p x * n) * (↑(A*x:ℕ)+a) := by
  induction n with
  | zero => simp [orbit]
  | succ n ih =>
    have b := translate_at c (e n (Nat.lt_succ_self n))
    have prev := ih (fun j lt => e j (lt.trans (Nat.lt_succ_self n)))
    rw [Nat.mul_succ,Nat.mul_succ,shortcut_orbit_add,pow_add,mul_assoc,b,
      mul_left_comm,prev,← mul_assoc,← pow_add,add_comm (oddSteps p x)]

theorem Power.translated (e : Power x p n)
    (c : ((3:ℤ)^oddSteps p x - 2^p)*a = scale l * intercept x p) :
    (2:ℤ)^(p*n) * (↑(scale l * orbit shortcut (p*n) x : ℕ)+a) =
      3^(oddSteps p x * n) * (↑(scale l*x:ℕ)+a) :=
  e.translated_at c

theorem moved_at {A : ℕ} (pos : 0 < A) (diff : orbit shortcut p x ≠ x)
    (c : ((3:ℤ)^oddSteps p x - 2^p)*a = A * intercept x p) :
    (↑(A * x : ℕ):ℤ)+a ≠ 0 := by
  intro z
  have b := translate_at c (y:=x) (fun _ _ => rfl)
  rw [z,mul_zero] at b
  have w := (mul_eq_zero.mp b).resolve_left (by positivity)
  have eq : A * orbit shortcut p x = A * x := by omega
  exact diff (Nat.eq_of_mul_eq_mul_left pos eq)

theorem moved (diff : orbit shortcut p x ≠ x)
    (c : ((3:ℤ)^oddSteps p x - 2^p)*a = scale l * intercept x p) :
    (↑(scale l * x : ℕ):ℤ)+a ≠ 0 :=
  moved_at (scale_pos l) diff c

theorem Power.link (e : Power x p n) (px : 0 < x) (pp : 0 < p) (pl : p ≤ l)
    (diff : orbit shortcut p x ≠ x) :
    ∃ a, Link (scale l*3^l) (scale l*x) (scale l*orbit shortcut (p*n) x)
      (p*n) (oddSteps p x*n) a := by
  obtain ⟨a,size,c⟩ := shift_exists x pp pl
  exact ⟨a,Nat.mul_pos (scale_pos l) px,Nat.mul_pos (scale_pos l) (shortcut_positive px _),
    Nat.mul_le_mul_right _ (oddSteps_le p x),size,moved diff c,e.translated c⟩

theorem Block.dichotomy (e : Block l x t) (px : 0 < x) :
    (∃ p, 0 < p ∧ p ≤ l ∧ p ≤ t ∧ orbit shortcut p x = x) ∨
    ∃ u a, Link (scale l*3^l) (scale l*x) (scale l*orbit shortcut t x) t u a := by
  obtain ⟨p,n,pp,pl,pn,rfl,power⟩ := e
  by_cases eq : orbit shortcut p x = x
  · exact Or.inl ⟨p,pp,pl,Nat.le_mul_of_pos_right _ pn,eq⟩
  exact Or.inr ⟨_,power.link px pp pl eq⟩

end
end Sparse
end ConjectureLab.Collatz
