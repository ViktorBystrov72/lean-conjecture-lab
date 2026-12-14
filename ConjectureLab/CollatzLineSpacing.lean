module

public import ConjectureLab.CollatzClockStrips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzPeriodLine
public import ConjectureLab.LogTwoThreeCertificate

/-!
# Separating the clocks on the exceptional line

A dense enough window gives one small pair of integer coefficients
whose logarithmic form is also small. Both bounds depend on the
window length and the number of points, regardless of the offset.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

namespace Packing
variable {ι : Type*} {s : Finset ι} {x y : ι → ℝ} {H G : ℝ}

/-- Minimize the horizontal distance. On a nonvertical line
the same pair minimizes the vertical distance. -/
theorem closest (many : 1 < s.card) (inj : Set.InjOn x ↑s)
    (line : OneLine s x y) (hp : 0 ≤ H) (gp : 0 ≤ G)
    (h : Span s x H) (g : Span s y G) :
    ∃ i ∈ s, ∃ j ∈ s, x i < x j ∧
      ((s.card:ℝ)-1)*|x j-x i| ≤ H ∧ ((s.card:ℝ)-1)*|y j-y i| ≤ G := by
  classical
  let pairs := (s ×ˢ s).filter (fun z => z.1 ≠ z.2)
  obtain ⟨i,hi,j,hj,diff⟩ := one_lt_card.mp many
  have ne : pairs.Nonempty :=
    ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,diff⟩⟩
  obtain ⟨⟨u,v⟩,hm,small⟩ := pairs.exists_min_image (fun z => |x z.1-x z.2|) ne
  obtain ⟨pair,uv⟩ := mem_filter.mp hm
  obtain ⟨hu,hv⟩ := mem_product.mp pair
  have xn : x u ≠ x v := fun e => uv (inj hu hv e)
  have sep (r : ι) (hr : r ∈ s) (t : ι) (ht : t ∈ s) (diff : r ≠ t) :
      |x u-x v| ≤ |x r-x t| :=
    small (r,t) (mem_filter.mpr ⟨mem_product.mpr ⟨hr,ht⟩,diff⟩)
  have left := (spaced hp h sep).resolve_right (abs_pos.mpr (sub_ne_zero.mpr xn)).not_ge
  obtain ⟨d,e,dn,eq⟩ := line
  have vert (r : ι) (hr : r ∈ s) (t : ι) (ht : t ∈ s) (diff : r ≠ t) :
      |y u-y v| ≤ |y r-y t| := by
    apply le_of_mul_le_mul_left _ (abs_pos.mpr dn)
    rw [← abs_mul,← abs_mul,eq u hu v hv,eq r hr t ht,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (sep r hr t ht diff) (abs_nonneg _)
  have right : ((s.card:ℝ)-1)*|y u-y v| ≤ G := by
    rcases spaced gp g vert with s | z
    · exact s
    rw [le_antisymm z (abs_nonneg _),mul_zero]
    exact gp
  rcases lt_or_gt_of_ne xn with l | l
  · exact ⟨u,hu,v,hv,l,by rwa [abs_sub_comm],by rwa [abs_sub_comm]⟩
  exact ⟨v,hv,u,hu,l,left,right⟩

end Packing


open Packing

variable {ι : Type*} {s : Finset ι} {p u : ι → ℕ} {a b : ℕ} {H G : ℝ}

/-- The determinant test gives a line whenever the area bound fails.
A short increment on that line controls both coordinates at once. -/
theorem small_form (pos : 0 < a+b) (inj : Set.InjOn (clock a b p u) ↑s)
    (hp : 0 ≤ H) (gp : 0 ≤ G) (many : 1 < s.card) (dense : 16*H*G < s.card)
    (box : Span s (clock a b p u) H)
    (thin : Span s (fun i => gap (p i) (u i)) G) :
    ∃ P U : ℕ, 0 < P ∧ ((s.card:ℝ)-1)*P ≤ 2*H ∧
      ((s.card:ℝ)-1)*|LogTwoThree.diff P U| ≤ G := by
  have line := (area_or_line box thin hp gp inj (clock_grid pos s p u)).resolve_left dense.not_ge
  obtain ⟨i,hi,j,hj,lt,width,height⟩ := closest many inj line hp gp box thin
  have gt : a*p i + b*u i < a*p j + b*u j := by unfold clock at lt; exact_mod_cast lt
  obtain ⟨P,U,pp,hp,le⟩ := lift_difference pos gt
  have nonneg : (0:ℝ) ≤ s.card-1 := sub_nonneg.mpr (by exact_mod_cast many.le)
  have lift : (P:ℝ) ≤ 2 * |clock a b p u j-clock a b p u i| := by
    rw [abs_of_pos (sub_pos.mpr lt)]
    unfold clock
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub gt.le] using
      (Nat.cast_le (α := ℝ)).mpr hp
  exact ⟨P,U,pp,by linarith only [width,mul_le_mul_of_nonneg_left lift nonneg],
    (mul_le_mul_of_nonneg_left le nonneg).trans height⟩

/-- Eliminate the two short coordinates from a lower bound for their
product. The exponents need not agree. -/
theorem product_bound {r P E K : ℝ} {m n : ℕ}
    (rp : 0 ≤ r) (pp : 0 ≤ P) (ep : 0 ≤ E) (kp : 0 ≤ K)
    (small : r*P ≤ 2*H) (thin : r*E ≤ G) (low : 1 ≤ K*P^m*E^n) :
    r^(m+n) ≤ K*(2*H)^m*G^n := by
  have hp : 0 ≤ 2*H := (mul_nonneg rp pp).trans small
  calc
    _ ≤ r^(m+n)*(K*P^m*E^n) := le_mul_of_one_le_right (by positivity) low
    _ = K*(r*P)^m*(r*E)^n := by rw [pow_add,mul_pow,mul_pow]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) small _) kp)
      (pow_le_pow_left₀ (by positivity) thin _) (by positivity) (by positivity)

/-- A bound in terms of the two spans alone, including the case
where the points all lie on a line. -/
theorem line_or_power (pos : 0 < a+b) (inj : Set.InjOn (clock a b p u) ↑s)
    (hp : 0 ≤ H) (gp : 0 ≤ G)
    (box : Span s (clock a b p u) H)
    (thin : Span s (fun i => gap (p i) (u i)) G) :
    (s.card:ℝ) ≤ 16*H*G ∨ s.card ≤ 1 ∨
      ((s.card:ℝ)-1)^16 ≤ 16*(2*H)^15*G := by
  rcases le_or_gt (s.card:ℝ) (16*H*G) with ok | dense
  · exact Or.inl ok
  rcases le_or_gt s.card 1 with ok | many
  · exact Or.inr (Or.inl ok)
  obtain ⟨P,U,pp,width,height⟩ := small_form pos inj hp gp many dense box thin
  have nonneg : (0:ℝ) ≤ s.card-1 := sub_nonneg.mpr (by exact_mod_cast many.le)
  have low := LogTwoThree.uniform_bound pp U
  have b := product_bound (m := 15) (n := 1) nonneg (by positivity : (0:ℝ) ≤ P)
    (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 16) width height (by rwa [pow_one])
  exact Or.inr (Or.inr (by simpa only [pow_one] using b))

end Periods
end ConjectureLab.Collatz
