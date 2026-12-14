module

public import ConjectureLab.CollatzFluxRouting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Telescoping along a selected chain

Assign zero after a chain ends. Summing its successive drops
leaves exactly the square of the balance weight on an infinite
chain, with no contribution from a finite one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Flux

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

open InverseMass

open Midpoints

variable {H : ℕ} {A : Finset ℕ}

open Peaks

variable {F G : ℕ → ℝ} {α β : ℝ}

open Classical in
def stock (x i : ℕ) : ℝ :=
  if 0 < x ∧ Winner Set.univ (orbit shortcut i x) x i then carried i x else 0

open Classical in
def remainder (x : ℕ) : ℝ := if Ray x then survival x ^ 2 else 0

theorem stock_nonneg (x i : ℕ) : 0 ≤ stock x i := by
  unfold stock
  split
  · exact carried_nonneg _ _
  exact le_rfl

theorem stock_start (x : ℕ) : stock x 0 = initial x := by
  rcases eq_or_ne x 0 with rfl|a
  · simp [stock,initial]
  have hx := Nat.pos_of_ne_zero a
  by_cases e : clock x = 0
  · have f := read hx
    rw [e,orbit] at f
    have h : Winner Set.univ x x 0 := (winner_iff hx).mpr ⟨f,e⟩
    rw [stock,ite_eq_left ⟨hx,h⟩,initial,ite_eq_left e,full_eq hx h.toPeak]
  have s : ¬ (0 < x ∧ Winner Set.univ (orbit shortcut 0 x) x 0) :=
    fun h => e ((winner_iff hx).mp h.2).2
  rw [stock,ite_eq_right s,initial,ite_eq_right e]

theorem stock_strict (hx : 0 < x) (h : Winner Set.univ (orbit shortcut i x) x i) :
    stock x (i+1) < stock x i := by
  conv_rhs => rw [stock,ite_eq_left ⟨hx,h⟩]
  unfold stock
  split
  · exact carried_strict hx (Nat.lt_succ_self i)
  exact carried_pos hx _

theorem stock_off (h : ¬(0 < x ∧ Winner Set.univ (orbit shortcut i x) x i)) :
    stock x i = 0 ∧ stock x (i+1) = 0 := by
  have z : ¬(0 < x ∧ Winner Set.univ (orbit shortcut (i+1) x) x (i+1)) :=
    fun a => h ⟨a.1,a.2.prefix⟩
  rw [stock,stock,ite_eq_right h,ite_eq_right z]
  exact ⟨rfl,rfl⟩

theorem stock_limit (x : ℕ) : Tendsto (stock x) atTop (nhds (remainder x)) := by
  classical
  by_cases h : Ray x
  · rw [remainder,ite_eq_left h]
    exact (carried_limit h.1).congr' (Eventually.of_forall fun i => by
      rw [stock,ite_eq_left ⟨h.1,h.2 i⟩])
  rw [remainder,ite_eq_right h]
  apply tendsto_const_nhds.congr'
  rcases eq_or_ne x 0 with rfl|e
  · exact Eventually.of_forall fun i => by simp [stock]
  have px := Nat.pos_of_ne_zero e
  obtain ⟨t,a⟩ := chain_ends px h
  filter_upwards [eventually_ge_atTop t] with i l
  refine (stock_off ?_).1.symm
  rintro ⟨_,w⟩
  have p := shortcut_positive px i
  obtain ⟨e,g⟩ := (winner_iff p).mp w
  exact l.not_gt (g ▸ a _ p e)

end
end Flux
end ConjectureLab.Collatz
