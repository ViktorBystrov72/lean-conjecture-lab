module

public import ConjectureLab.CollatzTallyNine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Comparing a path with two reference endpoints

At a height M the extra factor on one binary move in the
right-endpoint coordinate is at most (M+1)/M. Integer comparison
with the entering and leaving levels will force a coded visit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {Y : ℕ → ℕ} {M z w t d a b h s r : ℕ}

theorem upper_step (hi : M ≤ z) (move : Allowed z w) :
    (2*M)*(w+1) ≤ 3^rise z w*(M+1)*(z+1) := by
  rw [Nat.mul_comm 2,Nat.mul_assoc,top_edge move,Nat.mul_left_comm,Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith only [(Nat.mul_le_mul_left M (bounds z).2),hi]

theorem upper (hi : ∀ i < t, M ≤ Y i) (walk : ∀ i < t, Allowed (Y i) (Y (i+1))) :
    (2*M)^t * (Y t+1) ≤ 3^weight Y t * (M+1)^t * (Y 0+1) := by
  induction t with
  | zero => simp [weight]
  | succ i ih =>
    have old := ih (fun j lt => hi j (by omega)) (fun j lt => walk j (by omega))
    have step := upper_step (hi i (Nat.lt_succ_self _)) (walk i (Nat.lt_succ_self _))
    calc
      _ = (2*M)^i*((2*M)*(Y (i+1)+1)) := by rw [pow_succ,mul_assoc]
      _ ≤ (2*M)^i*(3^rise (Y i) (Y (i+1))*(M+1)*(Y i+1)) := Nat.mul_le_mul_left _ step
      _ = 3^rise (Y i) (Y (i+1))*(M+1)*((2*M)^i*(Y i+1)) := by ring
      _ ≤ 3^rise (Y i) (Y (i+1))*(M+1)*(3^weight Y i*(M+1)^i*(Y 0+1)) :=
        Nat.mul_le_mul_left _ old
      _ = _ := by rw [weight_next,pow_add,pow_succ (M+1)]; ring

theorem bracket (pos : 0 < M)
    (before : 3^a*(z+1) ≤ 3^b*(s+1)) (after : 3^(b+d)*(r+1) < 3^(a+h)*(w+1))
    (growth : (2*M)^t*(w+1) ≤ 3^d*(M+1)^t*(z+1))
    (cert : 3^h*(M+1)^t*(s+1) ≤ (2*M)^t*(r+1)) : False := by
  have before' := Nat.mul_le_mul_left (3^h*3^d*(M+1)^t) before
  have after' := Nat.mul_lt_mul_of_pos_left after (show 0 < (2*M)^t by positivity)
  have growth' := Nat.mul_le_mul_left (3^(a+h)) growth
  have cert' := Nat.mul_le_mul_left (3^(b+d)) cert
  rw [pow_add,pow_add] at after'
  rw [pow_add] at growth' cert'
  nlinarith only [before',after',growth',cert']

end
end Tally
end ConjectureLab.Collatz
