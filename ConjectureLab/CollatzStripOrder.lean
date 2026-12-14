module

public import ConjectureLab.CollatzStripDivisible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Additive order of the last crossings

Split a restored comparison at a true odd count. If the first part
misses and the second starts beyond its own last crossing, the sum
must miss. In particular the last index never increases on taking
a positive multiple.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

variable {n i j q v d : ℕ}

theorem split_miss (px : 0<x) (a : ¬Over p u x)
    (b : ∀ k ≥ u, ¬Over q v (path x k)) : ¬Over (p+q) (u+v) x := by
  obtain ⟨k,e⟩ := odd_clock px u
  have sm : u ≤ k := e ▸ oddSteps_le k x
  have f : orbit grow u x = 2^k * path x k := by rw [← e,restore]; rfl
  have one : orbit grow u x < 2^p*x := lt_of_not_ge a
  have two : orbit grow v (path x k) < 2^q * path x k := lt_of_not_ge (b _ sm)
  apply not_le_of_gt
  change orbit grow (u+v) x < 2^(p+q)*x
  calc
    _ = 2^k * orbit grow v (path x k) := by rw [grow_add,f,grow_scale]
    _ < 2^k*(2^q*path x k) := Nat.mul_lt_mul_of_pos_left two (by positivity)
    _ = 2^q*orbit grow u x := by rw [f,mul_left_comm]
    _ < 2^q*(2^p*x) := Nat.mul_lt_mul_of_pos_left one (by positivity)
    _ = _ := by rw [← mul_assoc,← pow_add,add_comm q]

theorem after_index (h : Last p u (path n i)) (l : i < j) :
    ¬Over p u (path n j) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le l.le
  rw [path,shortcut_orbit_add]
  exact h.after a (by omega)

theorem last_sum (pn : 0<n) (a : Last p u (path n i)) (b : Last q v (path n j))
    (h : Over (p+q) (u+v) (path n k)) : k ≤ i ∨ k+u ≤ j := by
  by_cases e : k ≤ i
  · exact .inl e
  right
  by_contra! l
  refine split_miss (x:=path n k) (shortcut_positive pn k) (after_index a (by omega)) ?_ h
  intro t lt
  rw [path,path,← shortcut_orbit_add]
  exact after_index b (j:=k+t) (by omega)

theorem miss_multiple (h : Last p u x) (pos : 0 < i) (pd : 0<d) :
    ¬Over (p*d) (u*d) (path x i) := by
  induction d generalizing i with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl|lt
    · rw [zero_add,mul_one,mul_one]
      exact h.after i pos
    rw [Nat.mul_succ,Nat.mul_succ,add_comm _ p,add_comm _ u]
    apply split_miss (x:=path x i) (shortcut_positive (show 0<x by have := h.odd; omega) i) (h.after i pos)
    intro t _
    rw [path,path,← shortcut_orbit_add]
    exact ih (i:=i+t) (by omega) lt

theorem last_multiple (h : Last p u (path n i)) (pd : 0<d)
    (g : Over (p*d) (u*d) (path n j)) : j ≤ i := by
  by_contra! lt
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le lt.le
  rw [path,shortcut_orbit_add] at g
  exact miss_multiple h (i:=t) (by omega) pd g

theorem final_multiple (pn : 0<n) (inj : InjectiveOrbit n)
    (a : Near n p u) (b : Near n (p*d) (u*d)) (pd : 0<d)
    (f : Final n p i) (g : Final n (p*d) j) : j ≤ i :=
  last_multiple ((final_iff pn inj a).mp f) pd ((final_iff pn inj b).mp g).over

end
end PrefixForest
end ConjectureLab.Collatz
