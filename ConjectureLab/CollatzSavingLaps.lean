module

public import ConjectureLab.CollatzPrimitiveEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Recovering complete laps from the action on classes

The number of edges is the odd count, and the sum of their labels
is the shortcut period. Both directions also work with an initial
transient of arbitrary length.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n m x y k p u d i j : ℕ}

def Lap (n p u : ℕ) := ∃ t, Path p u (orbit shortcut t n) (orbit shortcut t n)

theorem Lap.positive (l : Lap n p u) (pn : 0 < n) (hp : 0 < p) : 0 < u := by
  obtain ⟨t,a⟩ := l
  by_contra! le
  have e := image_of_path a
  rw [show u=0 by omega,orbit] at e
  exact (lt_mul_of_one_lt_left (shortcut_positive pn t)
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hp.ne')).ne e

theorem lap_iff (pn : 0 < n) :
    Lap n p u ↔ Same (orbit grow u n) (2^p*n) := by
  constructor
  · rintro ⟨t,l⟩
    use oddSteps t n
    rw [← grow_add,add_comm,grow_add,restore,grow_scale,image_of_path l,
      grow_scale,restore,mul_left_comm]
  · rintro ⟨d,e⟩
    rw [← grow_add,add_comm,grow_add,grow_scale] at e
    obtain ⟨t,v,r⟩ := read_exists pn d
    have a := path_to_odd pn r.1 r.2
    have b : orbit grow (d+u) n = 2^(t+p)*v := by
      rw [grow_add,e,r.1,add_comm t,pow_add,mul_assoc]
    have h := path_to_odd pn b r.2
    have q := h.2
    rw [oddSteps_add,a.2] at q
    refine ⟨t,?_,Nat.add_left_cancel q⟩
    exact ((shortcut_orbit_add t p n).symm.trans h.1).trans a.1.symm

theorem repetition (pn : 0 < n) :
    ¬InjectiveOrbit n ↔ ∃ p u, 0 < p ∧ 0 < u ∧ Same (orbit grow u n) (2^p*n) := by
  rw [repeated_iff_cycle]
  constructor
  · rintro ⟨t,p,h,e⟩
    have q : Lap n p (oddSteps p (orbit shortcut t n)) := ⟨t,e,rfl⟩
    exact ⟨_,_,h,q.positive pn h,(lap_iff pn).mp q⟩
  · rintro ⟨p,u,h,_,a⟩
    obtain ⟨t,l⟩ := (lap_iff pn).mpr a
    exact ⟨t,p,h,l.1⟩

theorem Lap.time_pos (l : Lap n p u) (hu : 0 < u) : 0 < p := by
  obtain ⟨t,a⟩ := l
  exact hu.trans_le (a.2.symm.le.trans (oddSteps_le _ _))

/-- Dividing a class by a binary factor preserves every possible
pair of lap labels. -/
theorem lap_core (pn : 0 < n) (px : 0 < x) (c : Same n (2^k*x)) :
    Lap n p u ↔ Lap x p u := by
  have a := c.iterate u
  rw [grow_scale] at a
  have b := c.scale p
  rw [mul_left_comm] at b
  rw [lap_iff pn,lap_iff px,← same_scale k (orbit grow u x) (2^p*x)]
  exact ⟨fun h => a.symm.trans (h.trans b),fun h => a.trans (h.trans b.symm)⟩

theorem rank_lap (a : Rank n k) (l : Lap n p u) (pn : 0 < n) :
    Rank (orbit grow u n) (p+k) :=
  rank_same ((lap_iff pn).mp l).symm (rank_scale a p)

/-- Equality of two normalized classes forces an actual lap. -/
theorem lap_of_equal (pn : 0 < n) (hs : Same (orbit grow i n) (2^k*x))
    (ht : Same (orbit grow (i+u) n) (2^(p+k)*x)) : Lap n p u := by
  rw [lap_iff pn,← same_iterate i]
  rw [← grow_add,add_comm u,grow_scale]
  rw [pow_add,mul_assoc] at ht
  exact ht.trans (hs.scale p).symm

theorem separation (pn : 0 < n) (inj : InjectiveOrbit n)
    (a : Rank (orbit grow i n) k)
    (hs : Same (orbit grow i n) (2^k*x))
    (ht : Same (orbit grow j n) (2^p*x))
    (b : Rank (orbit grow j n) p) (l : i ≤ j) : i = j := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [grow_add] at b
  have lo := (a.interval b (positive pn i)).1
  have h : Lap n (p-k) u := lap_of_equal pn hs (by rw [Nat.sub_add_cancel (by omega)]; exact ht)
  by_contra bad
  have gt : 0 < u := by omega
  exact (repetition pn).mpr ⟨_,_,h.time_pos gt,gt,(lap_iff pn).mp h⟩ inj

end
end Savings
end ConjectureLab.Collatz
