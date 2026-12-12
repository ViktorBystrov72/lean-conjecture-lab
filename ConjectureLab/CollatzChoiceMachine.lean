module

public import ConjectureLab.CollatzChoices
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A finite certificate for counting affine maps

The machine may keep more words than necessary. On rejection it supplies
an explicit smaller description of the same affine map. On acceptance it
only needs to remember a suffix. The integer weights certify a weighted
branching bound of 309/100, including all boundary states.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Choices
open Letter

abbrev State := Fin 31

inductive Edge where
  | go (s : State)
  | reject (replacement : List Letter)

structure Row where
  memory : List Letter
  weight : ℕ
  even : Edge
  deletion : Edge
  rise : Edge

def rows : List Row := [
  ⟨[], 2000, .go 0, .go 0, .go 1⟩,
  ⟨[u], 1088, .go 2, .reject [d,u], .go 1⟩,
  ⟨[u,e], 1184, .reject [d,e,u], .go 3, .go 4⟩,
  ⟨[u,e,d], 1504, .go 5, .go 6, .go 7⟩,
  ⟨[u,e,u], 1076, .go 2, .reject [u,e,d,u], .go 8⟩,
  ⟨[u,e,d,e], 1554, .go 9, .go 10, .go 11⟩,
  ⟨[u,e,d,d], 1019, .reject [d,e,e,d,u], .go 12, .go 13⟩,
  ⟨[u,e,d,u], 1035, .go 14, .reject [u,e,d,d,u], .go 1⟩,
  ⟨[u,e,u,u], 1070, .go 15, .reject [u,e,d,u,u], .go 1⟩,
  ⟨[u,e,d,e,e], 1654, .go 16, .go 17, .go 1⟩,
  ⟨[u,e,d,e,d], 1075, .reject [d,e,e,e,d,u], .go 18, .go 1⟩,
  ⟨[u,e,d,e,u], 1035, .go 19, .reject [u,e,d,e,d,u], .go 1⟩,
  ⟨[u,e,d,d,d], 1075, .reject [d,e,e,u,e,d], .go 20, .go 1⟩,
  ⟨[u,e,d,d,u], 1035, .go 21, .reject [u,e,d,d,d,u], .go 1⟩,
  ⟨[u,e,d,u,e], 1021, .reject [d,e,e,d,u,u], .go 22, .go 4⟩,
  ⟨[u,e,u,u,e], 1128, .reject [u,e,d,u,e,u], .go 23, .go 4⟩,
  ⟨[u,e,d,e,e,e], 1790, .go 0, .go 24, .go 1⟩,
  ⟨[u,e,d,e,e,d], 1143, .reject [d,e,e,e,e,d,u], .go 25, .go 1⟩,
  ⟨[u,e,d,e,d,d], 1143, .reject [d,e,e,e,u,e,d], .go 26, .go 1⟩,
  ⟨[u,e,d,e,u,e], 1021, .reject [d,e,e,e,d,u,u], .go 27, .go 4⟩,
  ⟨[u,e,d,d,d,d], 1143, .reject [d,e,e,d,e,d,u], .go 28, .go 1⟩,
  ⟨[u,e,d,d,u,e], 1021, .reject [d,e,e,u,e,d,u], .go 29, .go 4⟩,
  ⟨[u,e,d,u,e,d], 1000, .reject [d,e,e,u,u,e,d], .go 6, .go 7⟩,
  ⟨[u,e,u,u,e,d], 1330, .go 30, .go 6, .go 7⟩,
  ⟨[u,e,d,e,e,e,d], 1352, .reject [d,e,e,e,e,e,d,u], .go 0, .go 1⟩,
  ⟨[u,e,d,e,e,d,d], 1352, .reject [d,e,e,e,e,u,e,d], .go 0, .go 1⟩,
  ⟨[u,e,d,e,d,d,d], 1352, .reject [d,e,e,e,d,e,d,u], .go 0, .go 1⟩,
  ⟨[u,e,d,e,u,e,d], 1000, .reject [d,e,e,e,u,u,e,d], .go 6, .go 7⟩,
  ⟨[u,e,d,d,d,d,d], 1352, .reject [d,e,e,d,e,u,e,d], .go 0, .go 1⟩,
  ⟨[u,e,d,d,u,e,d], 1000, .reject [d,e,e,u,e,u,e,d], .go 6, .go 7⟩,
  ⟨[u,e,u,u,e,d,e], 1019, .reject [d,e,e,u,u,u,e,d], .go 10, .go 11⟩]

def row (q : State) : Row := rows[q.val]'q.isLt

def next (q : State) : Letter → Edge
  | e => (row q).even
  | d => (row q).deletion
  | u => (row q).rise

def value : Edge → ℕ
  | .go q => (row q).weight
  | .reject _ => 0

/-- A transition either remembers a suffix or supplies a proof of
non-minimality. The numerical assertions are all closed computations. -/
def Check (w : List Letter) : Edge → Prop
  | .go q => w.take (w.length - (row q).memory.length) ++ (row q).memory = w
  | .reject r => Reduces w r

instance (w : List Letter) (t : Edge) : Decidable (Check w t) := by
  cases t <;> unfold Check <;> infer_instance

def Valid (q : State) (a : Letter) : Prop :=
  Check ((row q).memory ++ [a]) (next q a)

instance (q : State) (a : Letter) : Decidable (Valid q a) := by
  unfold Valid
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem transitions (q : State) (a : Letter) : Valid q a := by
  have all : ∀ s : State, Valid s e ∧ Valid s d ∧ Valid s u := by decide +kernel
  cases a with
  | e => exact (all q).1
  | d => exact (all q).2.1
  | u => exact (all q).2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem row_bound : ∀ q : State, 1000 ≤ (row q).weight ∧
    100 * (value (next q e) + value (next q d) + 2 * value (next q u))
      ≤ 309 * (row q).weight := by decide +kernel

def Accept : State → List Letter → Prop
  | _, [] => True
  | q, a :: w => ∃ s, next q a = .go s ∧ Accept s w

theorem minimal_suffix {q : State} {p w : List Letter}
    (h : Minimal (p ++ ((row q).memory ++ w))) : Accept q w := by
  induction w generalizing p q with
  | nil => trivial
  | cons a w ih =>
    have valid := transitions q a
    unfold Valid at valid
    cases step : next q a with
    | reject r =>
      rw [step, Check] at valid
      have red := valid.context p w
      rw [List.append_assoc (row q).memory, List.singleton_append] at red
      exact (h _ red).elim
    | go s =>
      refine ⟨s, step, ?_⟩
      rw [step, Check] at valid
      let t := (row q).memory ++ [a]
      apply ih (p := p ++ t.take (t.length - (row s).memory.length))
      rw [List.append_assoc, ← List.append_assoc _ (row s).memory, show t.take
        (t.length - (row s).memory.length) ++ (row s).memory = t from valid]
      simpa only [t, List.append_assoc, List.singleton_append] using h

theorem Minimal.accepted {w : List Letter} (h : Minimal w) : Accept 0 w :=
  minimal_suffix (q := 0) (p := []) h


open Finset

def prepend (a : Letter) (s : Finset (List Letter)) : Finset (List Letter) :=
  s.image (a :: ·)

/-- All accepted words of a given length, entered through an edge. -/
def language : ℕ → Edge → Finset (List Letter)
  | _, .reject _ => ∅
  | 0, .go _ => {[]}
  | t+1, .go q =>
    (prepend e (language t (next q e)) ∪ prepend d (language t (next q d))) ∪
      prepend u (language t (next q u))

theorem Accept.mem {q : State} {w : List Letter} (h : Accept q w) :
    w ∈ language w.length (.go q) := by
  induction w generalizing q with
  | nil => simp [language]
  | cons a w ih =>
    obtain ⟨s, step, tail⟩ := h
    have key : a :: w ∈ prepend a (language w.length (next q a)) := by
      rw [step]
      exact mem_image.mpr ⟨w, ih tail, rfl⟩
    rw [List.length_cons, language]
    cases a with
    | e => exact mem_union_left _ (mem_union_left _ key)
    | d => exact mem_union_left _ (mem_union_right _ key)
    | u => exact mem_union_right _ key

def mass (s : Finset (List Letter)) : ℕ := ∑ w ∈ s, 2 ^ rises w

theorem mass_prepend (a : Letter) (s : Finset (List Letter)) :
    mass (prepend a s) = 2 ^ bit a * mass s := by
  unfold mass prepend
  rw [sum_image (by intro w _ v _ h; exact (List.cons.inj h).2), mul_sum]
  simp only [rises, pow_add]

theorem mass_union (s t : Finset (List Letter)) : mass (s ∪ t) ≤ mass s + mass t := by
  have eq : mass (s ∪ t) + mass (s ∩ t) = mass s + mass t := sum_union_inter
  omega

theorem mass_step (q : State) (t : ℕ) :
    mass (language (t+1) (.go q)) ≤ mass (language t (next q e)) +
      mass (language t (next q d)) + 2 * mass (language t (next q u)) := by
  rw [language]
  apply (mass_union _ _).trans
  apply (Nat.add_le_add_right (mass_union _ _) _).trans
  simp only [mass_prepend, bit, pow_zero, pow_one, one_mul]
  exact le_rfl

/-- A uniform upper bound for the weighted number of descriptions.
All calculations here and in the machine use natural numbers. -/
theorem language_bound (t : ℕ) (s : Edge) :
    100 ^ t * mass (language t s) * 1000 ≤ 309 ^ t * value s := by
  induction t generalizing s with
  | zero =>
    cases s with
    | reject r => simp [language, mass, value]
    | go q => simpa [language, mass, value, rises] using (row_bound q).1
  | succ t ih =>
    cases s with
    | reject r => simp [language, mass, value]
    | go q =>
      apply le_trans (Nat.mul_le_mul_right 1000
        (Nat.mul_le_mul_left (100 ^ (t+1)) (mass_step q t)))
      have b := Nat.mul_le_mul_left (309 ^ t) (row_bound q).2
      rw [value, pow_succ, pow_succ]
      have ee := ih (next q e)
      have dd := ih (next q d)
      have uu := ih (next q u)
      linarith only [ee, dd, uu, b]

theorem root_bound (t : ℕ) :
    100 ^ t * mass (language t (.go 0)) ≤ 2 * 309 ^ t := by
  have bound := language_bound t (.go 0)
  rw [show value (.go 0) = 2000 by rfl] at bound
  omega

end Choices
end ConjectureLab.Collatz
