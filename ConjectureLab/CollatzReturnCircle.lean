module

public import ConjectureLab.CollatzReturnScales
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A single multiplicative rotation

Use the reference order and the row multipliers to conjugate the
rational interval exchange to rotation on the half-open interval
from one to the radix.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace ReturnRotation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions Itinerary

def Band (z : ℚ) := 1 ≤ z ∧ z < radix

def coord (x : ℚ) := factor (label x)*x

def turn (z : ℚ) := if stride*z < radix then stride*z else stride*z/radix

variable {x y z : ℚ} {c d : ℕ}

theorem piece (m : c ∈ words) (p : UnitAt x c) :
    start c ≤ factor c*x ∧ factor c*x < stop c := by
  have a := (tiles c m).1
  exact ⟨mul_le_mul_of_nonneg_left p.1 a.le,mul_lt_mul_of_pos_left p.2 a⟩

theorem inside (m : c ∈ words) (p : UnitAt x c) : Band (factor c*x) := by
  obtain ⟨_,_,_,l,_,r,_⟩ := tiles c m
  obtain ⟨a,b⟩ := piece m p
  exact ⟨l.trans a,b.trans_le r⟩

theorem coord_band (u : Domain x) : Band (coord x) :=
  inside (label_spec u).1 (label_spec u).2

theorem coord_injective (u : Domain x) (v : Domain y) (e : coord x = coord y) : x=y := by
  obtain ⟨a,b⟩ := label_spec u
  obtain ⟨c,d⟩ := label_spec v
  have h : start (label x) ≤ coord x ∧ coord x < stop (label x) := piece a b
  have k : start (label y) ≤ coord y ∧ coord y < stop (label y) := piece c d
  rw [← e] at k
  have l : label x = label y := by
    rcases le_total (start (label x)) (start (label y)) with f|f
    · exact disjoint _ a _ c f (k.1.trans_lt h.2)
    · exact (disjoint _ c _ a f (h.1.trans_lt k.2)).symm
  rw [coord,coord,l] at e
  exact mul_left_cancel₀ (tiles _ c).1.ne' e

theorem coord_surjective (h : Band z) : ∃ x, Domain x ∧ coord x=z := by
  let s := words.toFinset.filter (fun c => start c ≤ z)
  have m : 243 ∈ s :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr initial.1,initial.2.trans_le h.1⟩
  obtain ⟨c,k,f⟩ := exists_max_image s start ⟨243,m⟩
  obtain ⟨mc,u⟩ := mem_filter.mp k
  have a := List.mem_toFinset.mp mc
  obtain ⟨p,_,_,_,lt,_,b⟩ := tiles _ a
  have l : z < stop c := by
    rcases b with eq|⟨d,kd,eq⟩
    · exact eq.symm ▸ h.2
    · by_contra! bad
      exact lt.not_ge (eq.trans_le (f d (mem_filter.mpr
        ⟨List.mem_toFinset.mpr kd,eq ▸ bad⟩)))
  have w : UnitAt (z/factor c) c := by
    unfold UnitAt
    rw [le_div_iff₀ p,div_lt_iff₀ p,mul_comm,mul_comm _ (factor c)]
    exact ⟨u,l⟩
  have d : Domain (z/factor c) := ⟨_,a,w⟩
  exact ⟨_,d,by rw [coord,(label_spec d).2.unique w,mul_div_cancel₀ _ p.ne']⟩

theorem multiplier (u : Domain x) :
    radix^carry (label x) (label (move x)) * coord (move x) = stride*coord x := by
  have h := (rows _ (onRow u).1).2
  rw [coord,coord,next_label u,label,move]
  linear_combination x * h

theorem conjugacy (u : Domain x) : coord (move x) = turn (coord x) := by
  have h := multiplier u
  have b := coord_band u.move_mem
  unfold turn
  rcases Nat.eq_zero_or_pos (carry (label x) (label (move x))) with eq|p
  · rw [eq,pow_zero,one_mul] at h
    rw [ite_eq_left (h.symm.trans_lt b.2),h]
  · have e : carry (label x) (label (move x)) = 1 :=
      le_antisymm (carry_le _ _) p
    rw [e,pow_one] at h
    have big : radix ≤ stride*coord x :=
      (le_mul_of_one_le_right radix_pos.le b.1).trans_eq h
    rw [ite_eq_right big.not_gt,← h,mul_div_cancel_left₀ _ radix_pos.ne']


end
end ReturnRotation
end ConjectureLab.Collatz
