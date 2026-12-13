module

public import ConjectureLab.CollatzCutExclusion
public import ConjectureLab.CollatzMeetings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact labels near the first nontrivial lower bound

The table is closed under all moves that leave a continuation above
two. The integer label changes by 10 on a rise, by −17 on a binary
deletion and by −27 on a ternary deletion.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {x y a b : ℕ}

def labels : List (ℕ × ℕ) :=
  [ (27, 0), (31, 3), (41, 10), (47, 13), (54, 17), (55, 17), (62, 20),
    (71, 23), (81, 27), (83, 27), (91, 29), (94, 30), (103, 32), (107, 33),
    (108, 34), (111, 34), (121, 36), (125, 37), (137, 39), (141, 40), (155, 42),
    (159, 43), (161, 43), (162, 44), (167, 44), (175, 45), (182, 46), (188, 47),
    (206, 49), (216, 51), (222, 51), (233, 52), (239, 53), (242, 53), (244, 54),
    (251, 54), (263, 55), (283, 57), (303, 59), (319, 60), (325, 61), (334, 61),
    (350, 62), (359, 63), (377, 64), (395, 65), (425, 67), (433, 68), (445, 68),
    (455, 69), (479, 70), (488, 71), (539, 73), (566, 74), (577, 75), (593, 75),
    (607, 76), (638, 77), (650, 78), (668, 78), (683, 79), (719, 80), (769, 82),
    (809, 83), (866, 85), (890, 85), (911, 86), (1025, 89), (1079, 90), (1154, 92),
    (1214, 93), (1367, 96), (1538, 99), (1619, 100), (1822, 103), (2051, 106), (2308, 109),
    (2429, 110), (3077, 116), (3644, 120), (4616, 126) ]

def keys : List ℕ := labels.map Prod.fst

def rating (x : ℕ) : ℕ := (labels.lookup x).getD 0

def exitTest (x y a b : ℕ) : Bool :=
  (eliminate 3 dead).testBit y || decide (y ∈ keys ∧ rating y + a = rating x + b)

def entryTest (x : ℕ) : Bool :=
  exitTest x (x/2) 17 0 && exitTest x (x/3) 27 0 &&
    (decide (x%2 = 0) || exitTest x ((3*x+1)/2) 17 27) &&
    decide (orbit shortcut 72 x = 1 ∨ orbit shortcut 72 x = 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem entries : keys.all entryTest = true := by decide +kernel

theorem key_count : keys.Nodup ∧ keys.length = 81 := by decide +kernel

theorem cover : ∀ i : Fin 48, (eliminate 3 dead).testBit i.val = true ∨ i.val ∈ keys := by
  decide +kernel

theorem Live.small (h : Live 3 x) (lt : x < 48) : x ∈ keys := by
  rcases cover ⟨x,lt⟩ with block | ok
  · have e : (eliminate 3 dead).testBit x = true := block
    rw [h.unmarked] at e
    contradiction
  · exact ok

theorem exits (h : x ∈ keys) :
    exitTest x (x/2) 17 0 = true ∧ exitTest x (x/3) 27 0 = true ∧
    (x%2 = 0 ∨ exitTest x ((3*x+1)/2) 17 27 = true) ∧
    (orbit shortcut 72 x = 1 ∨ orbit shortcut 72 x = 2) := by
  have yes := List.all_eq_true.mp entries x h
  simpa only [entryTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    and_assoc] using yes

theorem key_reaches (h : x ∈ keys) : ReachesOne step x := by
  rw [reachesOne_iff_shortcut]
  rcases (exits h).2.2.2 with e | e
  · exact ⟨72,e⟩
  · exact ⟨72+1,by rw [shortcut_orbit_add, e]; rfl⟩

theorem read_exit (ok : exitTest x y a b = true) (alive : Live 3 y) :
    y ∈ keys ∧ rating y + a = rating x + b := by
  simpa only [exitTest, alive.unmarked, Bool.false_or, decide_eq_true_eq] using ok

theorem read_binary (h : x ∈ keys) (edge : Allowed x y) (alive : Live 3 y) :
    y ∈ keys ∧ rating y + 17 = rating x + 27*rise x y := by
  rcases edge with rfl | ⟨odd,rfl⟩
  · simpa [rise] using read_exit (exits h).1 alive
  · have eq : rise x ((3*x+1)/2) = 1 := by unfold rise; split <;> omega
    rw [eq, Nat.mul_one]
    exact read_exit ((exits h).2.2.1.resolve_left (by omega)) alive

theorem read_ternary (h : x ∈ keys) (alive : Live 3 (x/3)) :
    x/3 ∈ keys ∧ rating (x/3) + 27 = rating x :=
  read_exit (exits h).2.1 alive


end
end Cuts
end ConjectureLab.Collatz
