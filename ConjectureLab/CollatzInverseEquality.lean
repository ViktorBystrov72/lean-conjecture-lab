module

public import ConjectureLab.CollatzInverseLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Equality at the cycle bound

A positive cycle attains the lower bound precisely when every odd
point on it is primitive. In that case every segment starting at
an odd input is already optimal for its endpoint and odd count.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace InverseMass
open Finset

noncomputable section

open Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

theorem zero_along (unit : ¬3 ∣ y) (per : y ∈ Periods.periodicPoints)
    (zero : excess y = 0) (i : ℕ) : excess (orbit shortcut i y) = 0 := by
  obtain ⟨p,l,e⟩ := per
  have h : Path i (oddSteps i y) y (orbit shortcut i y) := ⟨rfl,rfl⟩
  have lo := excess_path unit h
  rw [zero,zero_mul] at lo
  have b : i ≤ p*i := Nat.le_mul_of_pos_left i l
  have q : Path (p*i-i) (oddSteps (p*i-i) (orbit shortcut i y)) (orbit shortcut i y) y :=
    ⟨by rw [← shortcut_orbit_add,Nat.add_sub_of_le b,Periods.returns_mul e],rfl⟩
  have hi := excess_path (unit_orbit unit i) q
  rw [zero] at hi
  exact (nonpos_of_mul_nonpos_left hi (gain_pos _ _)).antisymm lo

theorem primitive_along (unit : ¬3 ∣ y) (per : y ∈ Periods.periodicPoints)
    (eq : excess y = 0) (i : ℕ) (odd : orbit shortcut i y % 2 = 1) :
    Primitive (orbit shortcut i y) := by
  apply (optimal_iff odd (unit_orbit unit i)).mpr
  intro t d z h
  apply loss_zero_price odd h
  have e := budget (unit_orbit unit i) h
  have ez : excess z = 0 := by
    rw [← h.1,← shortcut_orbit_add]
    exact zero_along unit per eq _
  rw [ez,zero_along unit per eq i,zero_mul,add_zero] at e
  exact e.antisymm (losses h).1

theorem primitive_upper (unit : ¬3 ∣ y) (per : y ∈ Periods.periodicPoints)
    (prim : ∀ i, orbit shortcut i y % 2 = 1 → Primitive (orbit shortcut i y)) :
    total y - 1 ≤ 3*(y : ℝ) := by
  obtain ⟨p,l,e⟩ := per
  apply le_of_tendsto (part_limit unit)
  refine Eventually.of_forall fun d => ?_
  obtain ⟨s,a⟩ := odd_clock (by omega : 0 < y) d
  have b : s ≤ p*s := Nat.le_mul_of_pos_left s l
  have count : d ≤ oddSteps (p*s) y := by
    rw [← Nat.add_sub_of_le b,oddSteps_add,a]
    omega
  have h : Path (p*s) (oddSteps (p*s) y) y y := ⟨Periods.returns_mul e s,rfl⟩
  have q := (losses h).2 unit (fun i _ => prim i)
  apply (part_mono y count).trans
  unfold loss at q
  linarith only [q,show 0 ≤ 3*(y:ℝ)*gain (p*s) (oddSteps (p*s) y) from
    mul_nonneg (by positivity) (gain_pos _ _).le]

theorem cycle_equality (pos : 0 < y) (per : y ∈ Periods.periodicPoints) :
    total y = 3*(y : ℝ)+1 ↔
      ∀ i, orbit shortcut i y % 2 = 1 → Primitive (orbit shortcut i y) := by
  have u := cycle_unit pos per
  constructor
  · intro eq
    apply primitive_along u per
    rw [excess,eq]
    ring
  · intro h
    exact le_antisymm (by linarith only [primitive_upper u per h]) (cycle_mass u per)

theorem strict_one : 4 < total 1 := by
  have u : ¬3 ∣ 1 := by decide
  have per : 1 ∈ Periods.periodicPoints := ⟨2,by decide,by decide⟩
  have p : 0 < (1:ℕ) := by decide
  have b := cycle_mass u per
  norm_num at b
  apply lt_of_le_of_ne b
  intro eq
  have a := (cycle_equality p per).mp (by norm_num; exact eq.symm)
  have pr : Primitive 1 := a 0 (by decide)
  exact pr ((full_of_reach p ⟨0,rfl⟩) 1)

end
end InverseMass
end ConjectureLab.Collatz
