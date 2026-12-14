module

public import ConjectureLab.CollatzCutSpeed
public import ConjectureLab.CollatzCutLabels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A gap in the set of net rise rates

For closed paths of positive binary length staying at least three,
a single rate is isolated below 63/100. The low-rate case forces every vertex
into the finite table, where the ordinary Collatz orbit of each vertex reaches one.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {x y t d b : ℕ}

theorem Passage.labels (path : Passage (Live 3) x t d b y) (key : x ∈ keys) :
    y ∈ keys ∧ rating y + 17*t + 27*b = rating x + 27*d := by
  induction path with
  | start => exact ⟨key,by simp⟩
  | binary _ move a ih =>
    obtain ⟨ok,eq⟩ := read_binary ih.1 move a
    exact ⟨ok,by have := ih.2; omega⟩
  | ternary _ a ih =>
    obtain ⟨ok,eq⟩ := read_ternary ih.1 a
    exact ⟨ok,by have := ih.2; omega⟩

theorem Passage.inside (path : Passage (Live 3) x t d b y) (key : x ∈ keys) :
    Passage (fun i => i ∈ keys) x t d b y := by
  induction path with
  | start => exact .start key
  | binary path move a ih => exact .binary ih move (read_binary (path.labels key).1 move a).1
  | ternary path a ih => exact .ternary ih (read_ternary (path.labels key).1 a).1

theorem Passage.outside (path : Passage (Live 3) x t d b y) (miss : y ∉ keys) :
    Passage (fun i => 48 ≤ i) x t d b y := by
  have hi : 48 ≤ y := le_of_not_gt (fun lt => miss (path.tail.small lt))
  induction path with
  | start => exact .start hi
  | binary path move a ih =>
    have ny := fun key => miss (read_binary key move a).1
    exact .binary (ih ny (le_of_not_gt (fun lt => ny (path.tail.small lt)))) move hi
  | ternary path a ih =>
    have ny := fun key => miss (read_ternary key a).1
    exact .ternary (ih ny (le_of_not_gt (fun lt => ny (path.tail.small lt)))) hi

theorem gap (path : Passage (fun i => 3 ≤ i) x t d b x) (pt : 0 < t) :
    (Passage (fun i => i ∈ keys) x t d b x ∧ ReachesOne step x ∧ 17*t+27*b = 27*d) ∨
    (Passage (fun i => 512 ≤ i) x t d b x ∧ 63*t+100*b < 100*d) := by
  have live := path.closed_live (by omega)
  by_cases key : x ∈ keys
  · have e := (live.labels key).2
    exact .inl ⟨live.inside key,key_reaches key,by omega⟩
  · have high := (live.outside key).closed_live (by omega)
    exact .inr ⟨high.change (fun _ h => h.jump),above_gap high pt⟩

theorem gap_iff (path : Passage (fun i => 3 ≤ i) x t d b x) (pt : 0 < t) :
    (x ∈ keys ↔ 100*d ≤ 63*t+100*b) ∧ (x ∈ keys ↔ 17*t+27*b = 27*d) := by
  have a := fun key => ((path.closed_live (by omega)).labels key).2
  have f := fun miss => above_gap
    (((path.closed_live (by omega)).outside miss).closed_live (by omega)) pt
  by_cases h : x ∈ keys
  · have := a h
    simp only [h,true_iff]
    omega
  · have := f h
    simp only [h,false_iff]
    omega


end
end Cuts
end ConjectureLab.Collatz
