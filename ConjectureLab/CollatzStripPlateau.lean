module

public import ConjectureLab.CollatzStripOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Multiples ending at the same point

After the first last crossing the normalized restored images
decrease strictly along the progression of odd counts. The multiples
that keep the original last point form an initial interval. On an
escaping orbit this interval is finite.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

variable {d e : ℕ}

theorem decreasing (h : Last p u x) (pos : 0<d) (l : d < e) :
    orbit grow (u*e) x < 2^(p*(e-d)) * orbit grow (u*d) x := by
  have g := h.down
  obtain ⟨k,a,y,v⟩ := h.returns
  have pu := (strict_sink v).member.rises
  have px : 0<x := by have := g.odd; omega
  obtain ⟨t,r⟩ := odd_clock px (u*d)
  have lt : 0<t := (Nat.mul_pos pu pos).trans_le (r ▸ oddSteps_le t x)
  have b := miss_multiple h lt (Nat.sub_pos_of_lt l)
  have f : orbit grow (u*d) x = 2^t*path x t := by rw [← r,restore]; rfl
  have z : u*e = u*d+u*(e-d) := by rw [← mul_add,Nat.add_sub_of_le l.le]
  rw [z,grow_add,f,grow_scale,mul_left_comm (2^(p*(e-d)))]
  exact Nat.mul_lt_mul_of_pos_left (lt_of_not_ge b) (Nat.two_pow_pos _)

theorem plateau (h : Last p u x) (pos : 0<d) (l : d ≤ e)
    (hit : Over (p*e) (u*e) x) : Last (p*d) (u*d) x := by
  refine ⟨?_,fun _ hi => miss_multiple h hi pos⟩
  rcases l.eq_or_lt with rfl|lt
  · exact hit
  have cmp := hit.trans_lt (decreasing h pos lt)
  rw [show p*e=p*(e-d)+p*d by rw [← mul_add,Nat.sub_add_cancel lt.le],pow_add,mul_assoc] at cmp
  exact (Nat.lt_of_mul_lt_mul_left cmp).le

theorem some_miss (h : Last p u x) (inj : InjectiveOrbit x) :
    ∃ e > 0, ¬Over (p*e) (u*e) x := by
  obtain ⟨_,_,_,v⟩ := h.returns
  have s := (strict_sink v).member
  have px := s.pos
  let R := (2:ℝ)^p / 3^u
  have gr : 1 < R := by
    apply (one_lt_div (by positivity : (0:ℝ)<3^u)).mpr
    exact_mod_cast s.gap
  obtain ⟨B,b⟩ := (injectiveOrbit_iff_adjusted px).mp inj
  obtain ⟨e,r⟩ := pow_unbounded_of_one_lt (B/x) gr
  have lim := (div_lt_iff₀ (by positivity : (0:ℝ)<x)).mp r
  have upper (d : ℕ) (hit : Over (p*d) (u*d) x) : R^d * x ≤ B := by
    obtain ⟨t,eq⟩ := odd_clock px (u*d)
    apply le_trans _ ((height_bounds px t).1.trans (b t))
    rw [height,eq]
    unfold R
    rw [div_pow,← pow_mul,← pow_mul,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have a : 2^(p*d)*x ≤ 2^t*orbit shortcut t x := by rw [← restore,eq]; exact hit
    exact_mod_cast a
  refine ⟨e,?_,fun hit => lim.not_ge (upper e hit)⟩
  by_contra! le
  rw [Nat.eq_zero_of_le_zero le] at lim
  exact lim.not_ge (upper 0 (by simp [Over,orbit]))

theorem plateau_end (h : Last p u x) (inj : InjectiveOrbit x) :
    ∃ D > 0, ∀ d > 0, Last (p*d) (u*d) x ↔ d ≤ D := by
  classical
  have ex := some_miss h inj
  let k := Nat.find ex
  have bad : 0<k ∧ ¬Over (p*k) (u*k) x := Nat.find_spec ex
  have hi : 1 < k := by
    have ne : k≠1 := by
      intro e
      apply bad.2
      rw [e,mul_one,mul_one]
      exact h.over
    omega
  refine ⟨k-1,by omega,fun d pos => ⟨fun g => ?_,fun le => ?_⟩⟩
  · exact le_of_not_gt fun lt => bad.2 (plateau h bad.1 (by omega : k ≤ d) g.over).over
  · have hit : Over (p*d) (u*d) x := by
      by_contra nope
      exact Nat.find_min ex (show d<k by omega) ⟨pos,nope⟩
    exact plateau h pos le_rfl hit

end
end PrefixForest
end ConjectureLab.Collatz
