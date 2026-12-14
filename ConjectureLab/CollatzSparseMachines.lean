module

public import ConjectureLab.CollatzSparsePrediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cover the input with few powers if prediction errors are rare

Starting immediately after the last error leaves at most three
pieces. An erroneous input itself costs just one additional piece.
The predictor and initial state can depend on the individual word.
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

variable {Q : Type} [Fintype Q]

theorem short_cover (le : t ≤ l) (x : ℕ) : ∃ k ≤ 1, Blocks l k x t := by
  rcases Nat.eq_zero_or_pos t with rfl|pos
  · exact ⟨0,by decide,.nil _⟩
  exact ⟨1,le_rfl,(one_block pos le x).piece⟩

theorem Predictor.final (P : Predictor Q) (b : Q) (hi : Fintype.card Q ≤ l)
    (good : ∀ j ∈ P.errors b x (s+t), j < s) :
    ∃ k ≤ 3, Blocks l k (orbit shortcut s x) t := by
  obtain ⟨i,p,pp,ip,e⟩ := machine_repeat P.correct (P.state b x s) hi
  rcases le_or_gt t i with le|lt
  · obtain ⟨k,c,h⟩ := short_cover (by omega : t ≤ l) (orbit shortcut s x)
    exact ⟨k,by omega,h⟩
  have rep : Repeats p (orbit shortcut i (orbit shortcut s x)) (t-i) := by
    intro j lj
    rw [shift_bit _ i j,shift_bit _ i (j+p),P.read b good (by omega),P.read b good (by omega),e j]
  obtain ⟨a,c,u⟩ := short_cover (by omega : i ≤ l) (orbit shortcut s x)
  obtain ⟨b,r,v⟩ := rep.pieces pp (by omega : p ≤ l)
  have h := u.join v
  rw [Nat.add_sub_of_le lt.le] at h
  exact ⟨a+b,by omega,h⟩

theorem Predictor.cover (P : Predictor Q) (b : Q) (hi : Fintype.card Q ≤ l) (x t : ℕ) :
    ∃ k ≤ 4*(P.errors b x t).card+3, Blocks l k x t := by
  have pl : 1 ≤ l := (Fintype.card_pos_iff.mpr ⟨b⟩).trans_le hi
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases any : (P.errors b x t).Nonempty
    · let s := (P.errors b x t).max' any
      have mem : s ∈ P.errors b x t := max'_mem _ any
      have st := ((P.errors_mem b).mp mem).1
      have count : (P.errors b x s).card < (P.errors b x t).card := by
        apply card_lt_card
        constructor
        · intro i m
          obtain ⟨le,e⟩ := (P.errors_mem b).mp m
          exact (P.errors_mem b).mpr ⟨le.trans st,e⟩
        · intro sub
          exact (lt_irrefl s) ((P.errors_mem b).mp (sub mem)).1
      obtain ⟨i,c,a⟩ := ih s st
      obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le (show s+1 ≤ t from st)
      have good : ∀ j ∈ P.errors b x (s+1+r), j < s+1 := by
        rw [← eq]
        exact fun j m => Nat.lt_succ_of_le (le_max' _ j m)
      obtain ⟨j,d,h⟩ := P.final b hi good
      exact ⟨i+1+j,by omega,eq.symm ▸ ((a.step (one_block (by decide) pl _)).join h)⟩
    have ok : ∀ j ∈ P.errors b x (0+t), j < 0 := by
      rw [zero_add]
      exact fun i m => False.elim (any ⟨i,m⟩)
    obtain ⟨k,c,h⟩ := P.final b hi ok
    exact ⟨k,by omega,h⟩

end
end Sparse
end ConjectureLab.Collatz
