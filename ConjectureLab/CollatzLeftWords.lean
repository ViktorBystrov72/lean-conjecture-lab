module

public import ConjectureLab.CollatzLeftNineteen
public import ConjectureLab.CollatzTallyNine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Eleven words paired with the nine-word visit rule

For a path whose states stay at least 1225, the next state is
large enough for the nineteen-cell comparison. The previous
nine-word count now determines both path parameters together
with the new count and the endpoint potentials.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

def codes : List ℕ := [242,3266,4898,7346,3672,4130,2064,386,578,866,432]

def Signal (x : ℕ) : Prop := ∃ a : ℕ, x/3^a ∈ codes

open scoped Classical in
def signals (X : ℕ → ℕ) (p : ℕ) : ℕ := ((range p).filter (fun i => Signal (X i))).card

theorem code_table :
    ((List.range 19).filter (fun i => cell i%2==1)).map (fun i => 2*cell (i+1)) = codes := by
  decide +kernel

theorem signal_iff : Signal x ↔ Marked cell 19 x := by
  unfold Signal
  rw [← code_table]
  simp only [List.mem_map,List.mem_filter,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨a,i,⟨lt,odd⟩,e⟩
    exact ⟨i,lt,odd,a,e.symm⟩
  · rintro ⟨i,lt,odd,a,e⟩
    exact ⟨a,i,⟨lt,odd⟩,e.symm⟩

theorem signal_count (X : ℕ → ℕ) (p : ℕ) : total cell 19 X p = signals X p := by
  rw [cycle19.size region3]
  unfold positions signals
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,signal_iff]

theorem safe19 (hi : 1225 ≤ x) : Safe (Live 3) cell 19 x :=
  .inr fun i lt => (table19 ⟨i,lt⟩).2.2.2.1.trans (by omega)

def leftHeight (x : ℕ) := height cell 19 x

def rightHeight (x : ℕ) := potential Tally.ref 27 x

theorem eleven (walk : ∀ i < p, Allowed (X i) (X (i+1))) (hi : ∀ i < p, 1225 ≤ X (i+1)) :
    leftHeight (X p) + 12*p = leftHeight (X 0) + 19*weight X p + signals X p := by
  have e := cycle19.path region3 walk (fun i lt => safe19 (hi i lt))
  rw [twelves,signal_count,mul_comm p] at e
  exact e

theorem nine (walk : ∀ i < p, Allowed (X i) (X (i+1))) (hi : ∀ i < p, 297 ≤ X i) :
    rightHeight (X p) + 17*p + Tally.visits X p = rightHeight (X 0) + 27*weight X p := by
  have e := Tally.count Tally.reference.toLap (fun i lt => Tally.high_ref (hi i lt)) walk
  rw [Tally.visit_count,mul_comm p] at e
  exact e

theorem parameters (walk : ∀ i < p, Allowed (X i) (X (i+1))) (hi : ∀ i ≤ p, 1225 ≤ X i) :
    p + 19*rightHeight (X 0) + 27*leftHeight (X p) =
      19*Tally.visits X p + 27*signals X p + 19*rightHeight (X p) + 27*leftHeight (X 0) ∧
    weight X p + 12*rightHeight (X 0) + 17*leftHeight (X p) =
      12*Tally.visits X p + 17*signals X p + 12*rightHeight (X p) + 17*leftHeight (X 0) := by
  have l := eleven walk (fun i lt => hi _ lt)
  have r := nine walk (fun i lt => le_trans (by decide : 297 ≤ 1225) (hi _ lt.le))
  constructor <;> omega

theorem closed_parameters (walk : ∀ i < p, Allowed (X i) (X (i+1)))
    (hi : ∀ i ≤ p, 1225 ≤ X i) (eq : X p = X 0) :
    p = 19*Tally.visits X p + 27*signals X p ∧
      weight X p = 12*Tally.visits X p + 17*signals X p := by
  have e := parameters walk hi
  rw [eq] at e
  constructor <;> omega

end
end CutPairs
end ConjectureLab.Collatz
