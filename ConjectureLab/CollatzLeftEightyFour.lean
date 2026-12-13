module

public import ConjectureLab.CollatzLeftSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exactly which labels allow an 84-step return?

The label must be the same at both ends. Its normalized endpoint
grows by at least 3^53 / 2^84. Only three of the eleven cells
have room for this much growth.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

def Admissible (X : ℕ → ℕ) (p : ℕ) :=
  (∀ k < p, Allowed (X k) (X (k+1))) ∧
  (∀ k < p, Safe (Live 3) cell 19 (X (k+1)))

theorem signal_schedule (g : Admissible X p) (l : Tag cell 19 (X 0) i a)
    (r : Tag cell 19 (X p) j b) :
    i+p ≡ j+8*signals X p [MOD 19] := by
  have e := cycle19.schedule region3 g.1 g.2 l r
  rw [twelves,signal_count] at e
  unfold Nat.ModEq at e ⊢
  omega

theorem same_label (g : Admissible X 84) (l : Tag cell 19 (X 0) i a)
    (r : Tag cell 19 (X 84) j b) (one : signals X 84 = 1) : i=j := by
  have e := signal_schedule g l r
  have := l.1
  have := r.1
  unfold Nat.ModEq at e
  omega

theorem same_depth (g : Admissible X 84) (l : Tag cell 19 (X 0) i a)
    (r : Tag cell 19 (X 84) i b) :
    53+b = a+weight X 84 ↔ signals X 84 = 1 := by
  have e := cycle19.path region3 g.1 g.2
  rw [twelves,signal_count,cycle19.tag_value region3 l,cycle19.tag_value region3 r] at e
  omega

theorem room (g : Admissible X 84) (l : Tag cell 19 (X 0) i a)
    (r : Tag cell 19 (X 84) i b) (one : signals X 84 = 1) :
    3^53*(2*cell (i+1)) < 2^84*(2*cell (i+1)+1) := by
  have eq := (same_depth g l r).mpr one
  have low := (prefix_iff.mp l.2.2).1
  have hi := (prefix_iff.mp r.2.2).2
  apply Nat.lt_of_mul_lt_mul_left (a := 3^b)
  calc
    _ = 3^(53+b)*(2*cell (i+1)) := by rw [pow_add]; ring
    _ = 3^weight X 84*(3^a*(2*cell (i+1))) := by rw [eq,pow_add]; ring
    _ < 3^weight X 84*(X 0+1) := Nat.mul_lt_mul_of_pos_left
      (Nat.lt_succ_of_le low) (by positivity)
    _ ≤ 2^84*(X 84+1) := binary_growth g.1
    _ ≤ 2^84*(3^b*(2*cell (i+1)+1)) := Nat.mul_le_mul_left _ hi
    _ = _ := by ring

def Wide (u : ℕ) := u=242 ∨ u=386 ∨ u=432

theorem room_table : ∀ i : Fin 19, cell i%2=1 →
    (3^53*(2*cell (i.val+1)) < 2^84*(2*cell (i.val+1)+1) ↔ Wide (2*cell (i.val+1))) := by
  simp only [Wide]
  decide +kernel

theorem long_gap (g : Admissible X 84) (l : Signal (X 0)) (r : Signal (X 84))
    (one : signals X 84 = 1) :
    ∃ u a b, Wide u ∧ X 0/3^a=u ∧ X 84/3^b=u ∧ 53+b=a+weight X 84 := by
  obtain ⟨i,a,f⟩ := tag_iff.mp (signal_iff.mp l)
  obtain ⟨j,b,t⟩ := tag_iff.mp (signal_iff.mp r)
  obtain rfl := same_label g f t one
  exact ⟨_,a,b,(room_table ⟨i,f.1⟩ f.2.1).mp (room g f t one),f.2.2,t.2.2,
    (same_depth g f t).mpr one⟩

end
end CutPairs
end ConjectureLab.Collatz
