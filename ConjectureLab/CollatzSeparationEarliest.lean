module

public import ConjectureLab.CollatzSeparationNovel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The earliest possible binary length is a record

Minimize the binary length of a hit over all points of a true
forward orbit, with a positive logarithmic gap. Any competing
smaller gap would split this hit into two shorter comparisons.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {p q u v x n : ℕ}

theorem Initial.split (s : Initial p x) (lt : q < p) (gap : 3^v < 2^q)
    (second : 3^u < 2^(p-q)) (px : 0 < x) : ¬ Over p (v+u) x := by
  obtain ⟨t,e⟩ := odd_clock px v
  have one : orbit grow v x < 2^q*x := lt_of_not_ge (s 0 q lt v gap)
  have pq := Nat.zero_lt_of_lt (binary_longer gap)
  have two : orbit grow u (orbit shortcut t x) < 2^(p-q)*orbit shortcut t x :=
    lt_of_not_ge (s t (p-q) (by omega) u second)
  apply not_le_of_gt
  change orbit grow (v+u) x < 2^p*x
  have back : orbit grow v x = 2^t*orbit shortcut t x := by rw [← e,restore]
  calc
    _ = 2^t*orbit grow u (orbit shortcut t x) := by rw [grow_add,back,grow_scale]
    _ < 2^t*(2^(p-q)*orbit shortcut t x) := Nat.mul_lt_mul_of_pos_left two (Nat.two_pow_pos _)
    _ = 2^(p-q)*orbit grow v x := by rw [back,Nat.mul_left_comm]
    _ < 2^(p-q)*(2^q*x) := Nat.mul_lt_mul_of_pos_left one (Nat.two_pow_pos _)
    _ = _ := by rw [← mul_assoc,← pow_add,Nat.sub_add_cancel lt.le]

theorem Initial.record (s : Initial p x) (px : 0 < x) (gap : 3^u < 2^p)
    (hit : Over p u x) : Record p u := by
  refine ⟨gap,?_⟩
  intro q lt v lo
  have less : v < u := by
    by_contra! ge
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le ge
    apply s 0 q lt _ lo
    change 2^q*x ≤ orbit grow (u+w) x
    rw [grow_add]
    exact (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by decide) lt.le)).trans
      (hit.trans ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 3^w)).trans (grow_lower _ _)))
  obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le less.le
  by_contra! bad
  have m : 3^w < 2^(p-q) := by
    apply lt_of_le_of_ne _ (powers_ne (by omega) _)
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos q)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3^v by positivity)
    rw [← pow_add,Nat.add_sub_of_le lt.le,Nat.mul_comm (3^v) (2^p),
      Nat.mul_left_comm (3^v),← pow_add]
    exact bad
  exact s.split lt lo m px hit

def Hit (n p : ℕ) : Prop :=
  ∃ i u, 3^u < 2^p ∧ Over p u (orbit shortcut i n)

theorem first_hit (pn : 0 < n) : ∃ p, Hit n p ∧ Initial p n := by
  classical
  obtain ⟨p,u,a⟩ := near_exists n
  have ex : ∃ j, Hit n j := ⟨p,0,u,a.1,a.initial pn⟩
  exact ⟨Nat.find ex,Nat.find_spec ex,fun i q lt v lo o =>
    Nat.find_min ex lt ⟨i,v,lo,o⟩⟩

theorem Initial.tail (s : Initial p n) (i : ℕ) : Initial p (orbit shortcut i n) := by
  intro j
  rw [← shortcut_orbit_add]
  exact s (i+j)

theorem earliest_record (pn : 0 < n) :
    ∃ p u i, Record p u ∧ Initial p n ∧ Over p u (orbit shortcut i n) := by
  obtain ⟨p,⟨i,u,gap,hit⟩,s⟩ := first_hit pn
  exact ⟨p,u,i,(s.tail i).record (shortcut_positive pn i) gap hit,s,hit⟩

end
end Separation
end ConjectureLab.Collatz
