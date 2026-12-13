module

public import ConjectureLab.CollatzLeftMeet
public import ConjectureLab.CollatzCutTour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An explicit cycle of nineteen left endpoints

Each of the nineteen vertices has a path to a known live key.
A separate certificate eliminates its ternary parent. These checks
identify the cycle on the actual boundary for floor three.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

def starts19 : List ℕ :=
  [27,121,1633,2449,3673,1836,918,459,2065,1032,516,258,129,193,289,433,216,108,54]

def digits19 : List ℕ := [2,3,1,1,0,0,0,2,0,0,0,0,1,1,1,0,0,0,0]

def cell (i : ℕ) := starts19[i%19]?.getD 0

def digit (i : ℕ) := digits19[i%19]?.getD 0

def feeds : List (List ℕ) :=
  [[],[],[2450,1225,1838,919,459,689,1034,517,258,129,194,97,146,73,110,55],
    [3674,1837,918,459,689,1034,517,258,129,194,97,146,73,110,55],
    [1836,918,459,689,1034,517,258,129,194,97,146,73,110,55],
    [918,459,689,1034,517,258,129,194,97,146,73,110,55],
    [459,689,1034,517,258,129,194,97,146,73,110,55],
    [689,1034,517,258,129,194,97,146,73,110,55],
    [1032,516,258,129,194,97,146,73,110,55],
    [516,258,129,194,97,146,73,110,55],[258,129,194,97,146,73,110,55],
    [129,194,97,146,73,110,55],[194,97,146,73,110,55],
    [290,145,218,109,54],[434,217,108],[],[],[],[]]

def excluded : List ℕ :=
  [1224,612,306,688,153,230,229,344,115,173,172,114,816,260,57,
    408,130,86,204,43,102,65,98,51,544,77,76,49,181,144,
    116,74,25,272,72,58,38,37,136,90,60,56,36,19,45,
    30,29,28,18,68,64,44,15,9,23,22,21,14,35,34,
    7,53,11,96,80,17,48,40,26,24,13,32,20,12,10,6,16,3,5,8,4]

def feedsKey : ℕ → List ℕ → Bool
  | x,[] => keys.contains x
  | x,y::ys => decide (3 ≤ x ∧ (y=x/2 ∨ (x%2=1 ∧ y=(3*x+1)/2) ∨ y=x/3)) && feedsKey y ys

theorem feeds_live {xs : List ℕ} (f : feedsKey x xs = true) : Live 3 x := by
  induction xs generalizing x with
  | nil =>
    have mem : x ∈ keys := by simpa [feedsKey] using f
    obtain ⟨_,_,_,pos,path⟩ := key_loop mem
    exact (path.closed_live (by omega)).head
  | cons y ys ih =>
    simp only [feedsKey,Bool.and_eq_true,decide_eq_true_eq] at f
    exact (ih f.2).prepend (by simpa only [Move,Allowed,or_assoc] using f.1.2) f.1.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem table19 : ∀ i : Fin 19,
    feedsKey (cell i) (feeds[i.val]?.getD []) = true ∧
    (eliminate 3 excluded).testBit (cell i/3) = true ∧
    quotient (cell i) (digit i) = cell (i.val+1) ∧
    cell i ≤ 3673 ∧ (i.val=0 ∨ cell i ≠ cell 0) := by decide +kernel

theorem cell_mod (i : ℕ) : cell (i%19) = cell i := by simp [cell]

theorem cell_leaf (i : ℕ) : Leaf (Live 3) (cell i) := by
  obtain ⟨g,b,_⟩ := table19 ⟨i%19,by omega⟩
  rw [← cell_mod i]
  refine ⟨feeds_live g,fun a => ?_⟩
  exact Bool.false_ne_true ((a.unmarked excluded).symm.trans b)

theorem cycle19 : LowerCycle (Live 3) cell digit 19 := by
  refine ⟨by decide,fun i => ⟨cell_leaf i,cell_leaf (i+1),?_⟩,?_,?_⟩
  · have e := (table19 ⟨i%19,by omega⟩).2.2.1
    change quotient (cell (i%19)) (digit (i%19)) = cell (i%19+1) at e
    rw [cell_mod,show digit (i%19) = digit i by simp [digit],
      show cell (i%19+1) = cell (i+1) by simp [cell,Nat.mod_add_mod]] at e
    exact e
  · intro i
    simp [cell]
  · intro i pos lt
    exact (table19 ⟨i,lt⟩).2.2.2.2.resolve_left pos.ne'

theorem region3 : Region (Live 3) :=
  live_region (by decide) ⟨_,(cell_leaf 0).1⟩

theorem twelves : levels digit 19 = 12 := by decide +kernel

end
end CutPairs
end ConjectureLab.Collatz
