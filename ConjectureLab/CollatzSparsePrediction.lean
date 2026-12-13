module

public import ConjectureLab.CollatzSparseBreaks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Correct predictions on a finite state space

A predictor sees each input parity after guessing it. Between two
errors its state follows a single map. The corresponding parity
segment has a bounded transient followed by a bounded period.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}
variable {K W g i j : ℕ}

open Bernstein

variable {Q : Type}

structure Predictor (Q : Type) where
  guess : Q → Bool
  update : Q → Bool → Q

def Predictor.state (P : Predictor Q) (b : Q) (x : ℕ) : ℕ → Q
  | 0 => b
  | i+1 => P.update (P.state b x i) (itinerary x i)

def Predictor.errors (P : Predictor Q) (b : Q) (x t : ℕ) : Finset ℕ :=
  (range t).filter fun i => itinerary x i ≠ P.guess (P.state b x i)

theorem Predictor.errors_mem (P : Predictor Q) (b : Q) :
    i ∈ P.errors b x t ↔ i < t ∧ itinerary x i ≠ P.guess (P.state b x i) := by
  simp only [errors,mem_filter,mem_range]

def Predictor.correct (P : Predictor Q) (b : Q) : Q := P.update b (P.guess b)

theorem Predictor.read (P : Predictor Q) (b : Q)
    (good : ∀ j ∈ P.errors b x (s+t), j < s) (lt : i < t) :
    itinerary (orbit shortcut s x) i = P.guess (P.correct^[i] (P.state b x s)) := by
  have bit (j : ℕ) (lj : j < t) :
      itinerary x (s+j) = P.guess (P.state b x (s+j)) := by
    by_contra ne
    exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) (good (s+j)
      ((P.errors_mem b).mpr ⟨by omega,ne⟩))
  have eq (j : ℕ) (lj : j ≤ t) : P.state b x (s+j) = P.correct^[j] (P.state b x s) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc,state,bit j lj,ih (by omega),Function.iterate_succ_apply']
      rfl
  rw [shift_bit,bit _ lt,eq _ lt.le]

theorem machine_repeat [Fintype Q] (f : Q → Q) (b : Q) (hi : Fintype.card Q ≤ l) :
    ∃ i p, 0 < p ∧ i+p ≤ l ∧ ∀ j : ℕ, f^[i+j] b = f^[i+(j+p)] b := by
  obtain ⟨r,s,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (l+1) => f^[i.val] b) (by rw [Fintype.card_fin]; omega)
  have pair : ∃ i k, i < k ∧ k ≤ l ∧ f^[i] b = f^[k] b := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact ⟨r.val,s.val,lt,Nat.le_of_lt_succ s.isLt,eq⟩
    · exact ⟨s.val,r.val,gt,Nat.le_of_lt_succ r.isLt,eq.symm⟩
  obtain ⟨i,k,lt,le,e⟩ := pair
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  refine ⟨i,p,by omega,le,fun j => ?_⟩
  rw [add_comm i j,show i+(j+p)=j+(i+p) by omega,Function.iterate_add_apply,
    Function.iterate_add_apply f j (i+p),e]

end
end Sparse
end ConjectureLab.Collatz
