module

public import ConjectureLab.CollatzCutGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Which vertices support the isolated rate?

A single closed tour in the enlarged graph covers the whole table.
Rotating it past a designated binary edge certifies a positive binary
length at every listed vertex.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {x y z a : ℕ} {xs : List ℕ}

def Link (x y : ℕ) := ∃ t d b, Passage (fun i => 3 ≤ i) x t d b y

theorem Link.same (h : 3 ≤ x) : Link x x := ⟨0,0,0,.start h⟩

theorem Link.join (h : Link x y) (k : Link y z) : Link x z := by
  obtain ⟨_,_,_,l⟩ := h
  obtain ⟨_,_,_,r⟩ := k
  exact ⟨_,_,_,l.then_path r⟩

theorem Link.one (h : Move x y) (hx : 3 ≤ x) (hy : 3 ≤ y) : Link x y := by
  rcases h with e | rfl
  · exact ⟨_,_,_,.binary (.start hx) e hy⟩
  · exact ⟨_,_,_,.ternary (.start hx) hy⟩

def follow (z : ℕ) : ℕ → List ℕ → Bool
  | x, [] => decide (x = z ∧ 3 ≤ x)
  | x, y :: ys => decide (3 ≤ x ∧ (y = x/2 ∨ (x%2 = 1 ∧ y = (3*x+1)/2) ∨ y = x/3)) &&
      follow z y ys

theorem follow_links (h : follow z x xs = true) :
    3 ≤ x ∧ Link x z ∧ ∀ i ∈ x :: xs, Link x i ∧ Link i z := by
  induction xs generalizing x with
  | nil =>
    simp only [follow,decide_eq_true_eq] at h
    obtain ⟨rfl,lo⟩ := h
    simp [Link.same lo,lo]
  | cons y ys ih =>
    simp only [follow,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨lo,edge⟩,next⟩ := h
    obtain ⟨ly,tail,split⟩ := ih next
    have move : Move x y := by simpa only [Move,Allowed,or_assoc] using edge
    have head := Link.one move lo ly
    refine ⟨lo,head.join tail,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | rest
    · exact ⟨Link.same lo,head.join tail⟩
    · obtain ⟨l,r⟩ := split _ rest
      exact ⟨head.join l,r⟩

def tour : List ℕ :=
  [ 41, 62, 31, 47, 71, 107, 161, 242, 121, 182, 91, 137, 206, 103, 155,
    233, 350, 175, 263, 395, 593, 890, 445, 222, 111, 55, 83, 125, 188, 94,
    47, 71, 107, 161, 242, 121, 182, 91, 137, 206, 103, 155, 233, 350, 175,
    263, 395, 593, 890, 445, 668, 334, 167, 251, 377, 566, 283, 141, 47, 71,
    107, 161, 242, 121, 182, 91, 137, 206, 103, 155, 233, 350, 175, 263, 395,
    593, 890, 445, 222, 111, 167, 251, 377, 566, 283, 425, 638, 319, 479, 239,
    359, 539, 809, 1214, 607, 911, 455, 683, 1025, 1538, 769, 1154, 577, 866, 433,
    650, 325, 162, 81, 27, 41, 62, 31, 47, 71, 107, 161, 242, 121, 182,
    91, 137, 206, 103, 155, 233, 350, 175, 263, 395, 593, 890, 445, 222, 111,
    167, 251, 377, 566, 283, 425, 638, 319, 159, 239, 359, 539, 809, 1214, 607,
    303, 455, 683, 1025, 1538, 769, 1154, 577, 866, 433, 216, 108, 54, 27, 41,
    62, 31, 47, 71, 107, 161, 242, 121, 182, 91, 137, 206, 103, 155, 233,
    350, 175, 263, 395, 593, 890, 445, 222, 111, 167, 251, 377, 566, 283, 425,
    638, 319, 479, 719, 1079, 1619, 2429, 3644, 1822, 911, 1367, 2051, 3077, 4616, 2308,
    1154, 577, 866, 433, 650, 325, 488, 244, 81, 27 ]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem tour_check : follow 27 41 tour.tail = true ∧ keys.all (fun x => tour.contains x) = true := by
  decide +kernel

theorem key_loop (h : x ∈ keys) :
    ∃ t d b, 0 < t ∧ Passage (fun i => 3 ≤ i) x t d b x := by
  have mem : x ∈ tour := by simpa using List.all_eq_true.mp tour_check.2 _ h
  obtain ⟨⟨s,e,f,l⟩,⟨t,d,b,r⟩⟩ := (follow_links tour_check.1).2.2 x mem
  have step : Allowed 27 41 := .inr ⟨rfl,rfl⟩
  have p := Passage.binary r step (show 3 ≤ 41 by decide)
  exact ⟨_,_,_,by omega,p.then_path l⟩

theorem key_iff (x : ℕ) :
    x ∈ keys ↔ ∃ t d b, 0 < t ∧ Passage (fun i => 3 ≤ i) x t d b x ∧ 17*t+27*b = 27*d := by
  constructor
  · intro h
    obtain ⟨t,d,b,pt,path⟩ := key_loop h
    exact ⟨t,d,b,pt,path,(gap_iff path pt).2.mp h⟩
  · rintro ⟨t,d,b,pt,path,eq⟩
    exact (gap_iff path pt).2.mpr eq


end
end Cuts
end ConjectureLab.Collatz
