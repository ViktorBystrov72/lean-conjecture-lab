module

public import ConjectureLab.CollatzPrimitive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# How the maximum saving changes along the orbit

A unit representative can be obtained at the cost of two doublings.
This bounds increments in the maximum saving by inverse times and
ensures that unbounded divisibility is a property of a whole component.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {n m x y k d j i : ℕ}

theorem unit_lift (pn : 0 < n) : ∃ y, ¬3 ∣ y ∧ Same (2^2*n) y := by
  by_cases unit : ¬3 ∣ n
  · exact ⟨_,scale_unit unit 2,Same.refl _⟩
  obtain ⟨a,x,od,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd pn.ne' 2 (by decide)
  have dx : 3 ∣ x := by
    by_contra h
    exact unit (scale_unit h a)
  refine ⟨2^a*(4*x+1),scale_unit (by omega) _,?_⟩
  rw [mul_left_comm]
  apply (same_scale _ _ _).mpr
  use 1
  rw [grow_scale]
  change 2^2*grow x = grow (4*x+1)
  rw [grow_odd (by omega : x%2=1),grow_odd (by omega : (4*x+1)%2=1)]
  ring

theorem Saves.push (a : Saves n k) (d : ℕ) : Saves (orbit grow d n) (k+d) := by
  obtain ⟨x,h⟩ := saves_iff.mp a
  obtain ⟨y,b⟩ := divisible (oddSteps_le d x)
  have e := h.iterate d
  rw [grow_scale,b,← mul_assoc,← pow_add] at e
  exact saves_iff.mpr ⟨_,e⟩

/-- Pull back through d applications of F. At most W_d+2 saved
steps are needed for the change of target. -/
theorem Saves.pull (a : Saves (orbit grow d n) j) (pn : 0 < n)
    (le : k+worst d+2 ≤ j) : Saves n k := by
  obtain ⟨x,h⟩ := saves_iff.mp (a.down le)
  have p := h.pos (positive pn d)
  obtain ⟨y,u,c⟩ := unit_lift (Nat.pos_of_mul_pos_left p)
  obtain ⟨v,q⟩ := worst_covers d y u
  apply saves_iff.mpr
  refine ⟨v,(same_iterate d _ _).mp ?_⟩
  rw [pow_add 2 (k+worst d),mul_assoc] at h
  rw [grow_scale,image_of_path q,← mul_assoc,← pow_add]
  exact h.trans (c.scale _)

theorem full_iterate (pn : 0 < n) (d : ℕ) : Full (orbit grow d n) ↔ Full n := by
  exact ⟨fun f k => (f _).pull pn le_rfl,
    fun f k => (Saves.push (f k) d).down (Nat.le_add_right _ _)⟩

theorem full_scale (n k : ℕ) : Full (2^k*n) ↔ Full n := by
  constructor
  · intro f j
    obtain ⟨d,c⟩ := f (k+j)
    exact ⟨d,c.unscale⟩
  · intro f j
    obtain ⟨d,c⟩ := f j
    exact ⟨d,(c.scale k).down (Nat.le_add_left _ _)⟩

theorem full_shortcut (pn : 0 < n) (t : ℕ) : Full (orbit shortcut t n) ↔ Full n := by
  have a := full_iterate pn (oddSteps t n)
  rwa [restore,full_scale] at a

theorem full_meeting (pn : 0 < n) (pm : 0 < m)
    (e : orbit shortcut i n = orbit shortcut j m) : Full n ↔ Full m := by
  rw [← full_shortcut pn i,← full_shortcut pm j,e]

theorem Rank.not_full (a : Rank n k) : ¬Full n := fun f => a.2 (f _)

theorem Rank.interval (a : Rank n k) (b : Rank (orbit grow d n) j)
    (pn : 0 < n) :
    k+d ≤ j ∧ j ≤ k+worst d+2 := by
  refine ⟨b.bound (Saves.push a.1 d),?_⟩
  by_contra! high
  exact a.2 (b.1.pull pn (by omega))

theorem Rank.forward (a : Rank n k) (pn : 0 < n) (d : ℕ) :
    ∃ e, d ≤ e ∧ e ≤ worst d + 2 ∧ Rank (orbit grow d n) (k+e) := by
  obtain ⟨j,b⟩ := rank_exists (mt (full_iterate pn d).mp a.not_full)
  obtain ⟨l,r⟩ := a.interval b pn
  exact ⟨j-k,by omega,by omega,by rwa [Nat.add_sub_of_le (by omega : k ≤ j)]⟩

theorem Rank.step (a : Rank n k) (pn : 0 < n) :
    ∃ e, 1 ≤ e ∧ e ≤ 4 ∧ Rank (grow n) (k+e) := by
  obtain ⟨e,l,h,b⟩ := a.forward pn 1
  rw [worst_one] at h
  exact ⟨e,l,h,b⟩

theorem rank_scale (a : Rank n k) (i : ℕ) : Rank (2^i*n) (i+k) := by
  obtain ⟨x,p,h⟩ := a.core
  apply p.rank
  rw [pow_add,mul_assoc]
  exact h.scale i

end
end Savings
end ConjectureLab.Collatz
