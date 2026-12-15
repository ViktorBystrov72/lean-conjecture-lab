module

public import ConjectureLab.CollatzRouteSeparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite words and averages over binary choices
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

variable {α : Type} [DecidableEq α]

def words (s : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | j+1 => (s ×ˢ words s j).image (fun p => p.1 :: p.2)

theorem mem_words {s : Finset α} {u : List α} :
    u ∈ words s n ↔ u.length = n ∧ ∀ e ∈ u, e ∈ s := by
  induction n generalizing u with
  | zero => simp [words]; exact fun h => by simp [h]
  | succ j ih =>
    cases u <;> simp [words,ih,and_comm,and_left_comm,and_assoc]

theorem cons_inj (s : Finset α) (n : ℕ) :
    Set.InjOn (fun p : α × List α => p.1 :: p.2) ↑(s ×ˢ words s n) := by
  intro i _ j _ h
  exact Prod.ext (List.cons.inj h).1 (List.cons.inj h).2

theorem card_words (s : Finset α) (n : ℕ) : #(words s n) = (#s)^n := by
  induction n with
  | zero => simp [words]
  | succ n ih => rw [words,card_image_of_injOn (cons_inj _ _),card_product,ih,pow_succ']

theorem sum_cons (s : Finset α) (n : ℕ) (f : List α → ℝ) :
    ∑ u ∈ words s (n+1), f u = ∑ a ∈ s, ∑ u ∈ words s n, f (a :: u) := by
  rw [words,sum_image (cons_inj _ _),sum_product]

def flips (n : ℕ) := words (univ : Finset Bool) n

theorem mem_flips : w ∈ flips n ↔ w.length = n := by simp [flips,mem_words]

theorem card_flips (n : ℕ) : #(flips n) = 2^n := by simp [flips,card_words]

theorem has_flips (n : ℕ) : (flips n).Nonempty :=
  card_pos.mp (by rw [card_flips]; positivity)

theorem average_cons (n : ℕ) (f : List Bool → ℝ) :
    (𝔼 w ∈ flips (n+1), f w) =
      𝔼 a : Bool, 𝔼 w ∈ flips n, f (a :: w) := by
  rw [flips,words,expect_image (cons_inj _ _),expect_product]
  rfl

theorem average_append (i j : ℕ) (f : List Bool → ℝ) :
    (𝔼 w ∈ flips (i+j), f w) =
      𝔼 u ∈ flips i, 𝔼 v ∈ flips j, f (u++v) := by
  induction i generalizing f with
  | zero => simp [flips,words]
  | succ i ih =>
    rw [Nat.succ_add,average_cons,average_cons]
    apply expect_congr rfl
    intro a _
    rw [ih]
    simp

theorem cut_average (l : i ≤ n) (f : List Bool → List Bool → ℝ) :
    (𝔼 w ∈ flips n, f (w.take i) (w.drop i)) =
      𝔼 u ∈ flips i, 𝔼 v ∈ flips (n-i), f u v := by
  conv_lhs => rw [← Nat.add_sub_of_le l,average_append]
  apply expect_congr rfl
  intro u hu
  apply expect_congr rfl
  intro v _
  rw [← mem_flips.mp hu,List.take_left,List.drop_left]

end
end ConjectureLab.Collatz.Route
