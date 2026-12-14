module

public import ConjectureLab.CollatzReturnTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Binary information in a list of visits

Store a binary string by the counts of ones in all its prefixes.
On the rational exchange these counts are floors of a rotation.
For integers they are the actual wrap counts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

def totalBits : ℕ → List ℕ → ℕ
  | j+1, c::d::v => carry c d + totalBits j (d::v)
  | _, _ => 0

abbrev Profile (n : ℕ) := Fin (n+1) → ℕ

def profile (n : ℕ) (v : List ℕ) : Profile n := fun i => totalBits i.val v

def binary (n : ℕ) := (catalogue (n+1)).image (profile n)

def actual (n x : ℕ) : Profile n := fun i => wraps i.val x

def model (n : ℕ) (r : ℝ) : Profile n := fun i => ⌊i.val*angle+r⌋₊

def point (x : ℚ) := Real.log (coord x:ℝ) / width

variable {x : ℚ} {j n z a c : ℕ} {v : List ℕ}

theorem point_range (u : Domain x) : 0 ≤ point x ∧ point x < 1 := by
  obtain ⟨l,r⟩ := coord_band u
  have a : 1 ≤ (coord x:ℝ) := by exact_mod_cast l
  exact ⟨div_nonneg (Real.log_nonneg a) width_pos.le,
    (div_lt_one width_pos).mpr (Real.log_lt_log (zero_lt_one.trans_le a) (by exact_mod_cast r))⟩

theorem model_step (u : Domain x) :
    (carry (label x) (label (move x)):ℝ) + point (move x) = angle + point x := by
  have rx : (0:ℝ) < radix := by exact_mod_cast radix_pos
  have sx : (0:ℝ) < stride := by exact_mod_cast stride_pos
  have a : (0:ℝ) < coord x := by exact_mod_cast zero_lt_one.trans_le (coord_band u).1
  have b : (0:ℝ) < coord (move x) := by
    exact_mod_cast zero_lt_one.trans_le (coord_band u.move_mem).1
  have e := congrArg (Rat.cast : ℚ → ℝ) (multiplier u)
  push_cast at e
  have q := congrArg Real.log e
  rw [Real.log_mul (by positivity) b.ne',Real.log_mul sx.ne' a.ne',Real.log_pow] at q
  unfold point angle
  field_simp [width_pos.ne']
  unfold width
  linarith only [q]

theorem route_bits (u : Domain x) (l : j ≤ n) :
    totalBits j (route (n+1) x) = ⌊j*angle + point x⌋₊ := by
  induction j generalizing n x with
  | zero =>
    have a := Nat.floor_eq_zero.mpr (point_range u).2
    simp [totalBits,a]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      have eq : totalBits (j+1) (route (n+2) x) =
          carry (label x) (label (move x)) + totalBits j (route (n+1) (move x)) := rfl
      rw [eq,ih u.move_mem (by omega)]
      have p := angle_pos
      have r := (point_range u.move_mem).1
      have h : ((j+1:ℕ):ℝ)*angle + point x =
          j*angle + point (move x) + (carry (label x) (label (move x)):ℝ) := by
        push_cast
        linarith only [model_step u]
      rw [h,Nat.floor_add_natCast (by positivity),add_comm]

theorem route_profile (u : Domain x) (n : ℕ) :
    profile n (route (n+1) x) = model n (point x) := by
  funext i
  exact route_bits u (Nat.le_of_lt_succ i.isLt)

theorem bits_of_chain (g : Chain z a c v) (l : j ≤ v.length) :
    totalBits j (c::v) = wraps j z := by
  induction g generalizing j with
  | single _ _ _ => rw [show j=0 by simp at l; exact l]; rfl
  | @extend x a b t i k w h rest ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have f := symbol_eq (List.get_mem words i) (show x/3^a=word i from h.first)
      have q := symbol_eq (List.get_mem words k) (show path x t/3^b=word k from h.last)
      rw [List.length_cons] at l
      rw [totalBits,wraps,bitAt,f,nextVisit,h.jump]
      change _ = carry _ (symbol (path x t)) + wraps j (path x t)
      rw [q,ih (Nat.le_of_succ_le_succ l)]
      rfl

theorem actual_profile (h : Begins z v) (len : v.length=n+1) :
    profile n v = actual n z := by
  obtain ⟨a,c,w,rfl,g⟩ := h
  rw [List.length_cons] at len
  funext i
  exact bits_of_chain g (by have := i.isLt; omega)


end
end ReturnRotation
end ConjectureLab.Collatz
