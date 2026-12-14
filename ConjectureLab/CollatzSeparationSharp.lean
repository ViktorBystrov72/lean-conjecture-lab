module

public import ConjectureLab.CollatzSeparationDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Records with a factor of two in logarithmic error

First minimize the binary length of a small negative error. Then
minimize the length of a still smaller positive error. An intervening
competitor would produce a shorter error of one of these two signs.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Separation
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers

variable {p q s u v : ℕ} {a b d : ℤ} {ε : ℝ}

structure Sharp (p u : ℕ) : Prop extends Record p u where
  margin : ∀ q < p, ∀ v, 3^v < 2^q → 2^(p+p)*3^v < 2^q*3^(u+u)

theorem signed_minima (he : 0 < ε) :
    ∃ p : ℕ, ∃ a : ℤ, 0 < drift p a ∧ drift p a < ε ∧
      ∀ s < p, ∀ d : ℤ, 0 < s → 0 < drift s d → 2*drift p a < drift s d := by
  classical
  have neg : ∃ q : ℕ, ∃ b : ℤ, -ε < drift q b ∧ drift q b < 0 := by
    obtain ⟨q,_,h⟩ := small_negative he
    exact ⟨q,h⟩
  let q := Nat.find neg
  obtain ⟨b,wide,nb⟩ : ∃ b : ℤ, -ε < drift q b ∧ drift q b < 0 := Nat.find_spec neg
  have pos : ∃ p : ℕ, ∃ a : ℤ, 0 < drift p a ∧ drift p a < -drift q b := by
    obtain ⟨p,u,_,h⟩ := small_positive (neg_pos.mpr nb)
    exact ⟨p,u,h⟩
  let p := Nat.find pos
  obtain ⟨a,pa,small⟩ : ∃ a : ℤ, 0 < drift p a ∧ drift p a < -drift q b :=
    Nat.find_spec pos
  refine ⟨p,a,pa,by linarith only [small,wide],?_⟩
  intro s ls d ps pd
  have old : -drift q b ≤ drift s d :=
    le_of_not_gt (fun lt => Nat.find_min pos ls ⟨d,pd,lt⟩)
  by_contra! near
  have diff := drift_sub ls.le a d
  rcases lt_or_ge (p-s) q with lt | ge
  · apply Nat.find_min neg lt
    exact ⟨a-d,by linarith only [wide,diff,near,small],
      by linarith only [diff,old,small]⟩
  · apply Nat.find_min pos (show p-s-q < p by omega)
    refine ⟨a-d-b,?_⟩
    rw [drift_sub ge]
    constructor <;> linarith only [diff,old,small,near]

theorem sharp_small (he : 0 < ε) :
    ∃ p u : ℕ, Sharp p u ∧ drift p u < ε := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨p,a,pa,small,better⟩ := signed_minima (lt_min he h3)
  have ha : 0 ≤ a := by
    by_contra! bad
    have low : (a:ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    have h := (lt_min_iff.mp small).2
    unfold drift at h
    have e := mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    nlinarith only [h,e,mul_le_mul_of_nonneg_right low h3.le]
  obtain ⟨u,rfl⟩ := Int.eq_ofNat_of_zero_le ha
  have twice : drift (p+p) (↑(u+u)) = 2*drift p u := by
    unfold drift; push_cast; ring
  refine ⟨p,u,⟨⟨above_iff.mp pa,?_⟩,?_⟩,(lt_min_iff.mp small).1⟩
  · intro q lt v lo
    have pq : 0 < q := Nat.zero_lt_of_lt (binary_longer lo)
    exact compare_iff.mp (by linarith only [pa,better q lt v pq (above_iff.mpr lo)])
  · intro q lt v lo
    exact compare_iff.mp (by rw [twice]; exact better q lt v (Nat.zero_lt_of_lt (binary_longer lo)) (above_iff.mpr lo))

theorem sharp_unbounded (B : ℕ) : ∃ p u, B < p ∧ Sharp p u := by
  obtain ⟨q,v,lt,r⟩ := records_unbounded B
  obtain ⟨p,u,s,small⟩ := sharp_small (above_iff.mpr r.gap)
  have le : q ≤ p := by
    by_contra! short
    exact lt_asymm (r.best p short u s.gap) (compare_iff.mp small)
  exact ⟨p,u,lt.trans_le le,s⟩

end
end Separation
end ConjectureLab.Collatz
