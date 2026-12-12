module

public import ConjectureLab.CollatzPeriodClocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Packing pairs of cycle coordinates

A rectangle can contain many points of a planar lattice if the
points lie on a single line. Outside that case the area bounds
the count, even if the rectangle is far from the origin.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Periods
open Finset

namespace Packing

variable {ι : Type*} {s : Finset ι} {x y : ι → ℝ} {H G : ℝ}

def Span (s : Finset ι) (x : ι → ℝ) (H : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, |x i-x j| ≤ H

/-- The two extreme points alone suffice to bound the number
of separated values once one uses their full span. -/
theorem spaced {d : ℝ} (hw : 0 ≤ H) (box : Span s x H)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |x i-x j|) :
    ((s.card:ℝ)-1)*d ≤ H ∨ d ≤ 0 := by
  rcases le_or_gt d 0 with dn | dp
  · exact .inr dn
  left
  rcases s.eq_empty_or_nonempty with rfl | ne
  · simp only [card_empty, Nat.cast_zero]
    linarith
  obtain ⟨a,ha,low⟩ := s.exists_min_image x ne
  let f := fun i => (x i-x a)/d
  let pos : ∀ i ∈ s, 0 ≤ f i := fun i hi =>
    div_nonneg (sub_nonneg.mpr (low i hi)) dp.le
  let bins := fun i => ⌊f i⌋₊
  have maps : Set.MapsTo bins ↑s ↑(range (⌊H/d⌋₊+1)) := by
    intro i hi
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_right (le_trans (le_abs_self _) (box i hi a ha)) dp.le
  have inj : Set.InjOn bins ↑s := by
    intro i hi j hj same
    by_contra bad
    have below (r : ι) (hr : r ∈ s) : (bins r:ℝ) ≤ f r := Nat.floor_le (pos r hr)
    have above (r : ι) : f r < (bins r:ℝ)+1 := Nat.lt_floor_add_one _
    have diff : |f i-f j| < 1 := by
      have lo := below i hi
      have up := above i
      rw [same] at lo up
      rw [abs_lt]
      constructor <;> linarith only [lo,up,below j hj,above j]
    unfold f at diff
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos dp,
      div_lt_iff₀ dp, one_mul] at diff
    exact not_lt_of_ge (sep i hi j hj bad) diff
  have b := card_le_card_of_injOn bins maps inj
  rw [card_range] at b
  have c : (s.card:ℝ) ≤ (⌊H/d⌋₊:ℝ)+1 := by exact_mod_cast b
  exact (le_div_iff₀ dp).mp (by linarith only [c,Nat.floor_le (div_nonneg hw dp.le)])

theorem spaced_le {d : ℝ} (hw : 0 ≤ H) (box : Span s x H)
    (dp : 0 ≤ d) (dw : d ≤ H)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → d ≤ |x i-x j|) :
    (s.card:ℝ)*d ≤ 2*H := by
  rcases spaced hw box sep with h | h
  · linarith
  · rw [le_antisymm h dp, mul_zero]
    positivity

/-- Every determinant of two differences either vanishes or has
absolute value at least one half. -/
def DiscreteArea (s : Finset ι) (x y : ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ t ∈ s, ∀ r ∈ s,
    (x i-x j)*(y t-y r) ≠ (y i-y j)*(x t-x r) →
      1/2 ≤ |(x i-x j)*(y t-y r) - (y i-y j)*(x t-x r)|

def OneLine (s : Finset ι) (x y : ι → ℝ) : Prop :=
  ∃ d e : ℝ, d ≠ 0 ∧ ∀ i ∈ s, ∀ j ∈ s, d*(y i-y j) = e*(x i-x j)


private theorem line_count {d e : ℝ} (horizontal : Span s x H)
    (vertical : Span s y G) (hp : 0 ≤ H) (gp : 0 ≤ G)
    (bound : |d| ≤ H) (rise : |e| ≤ G) (dn : d ≠ 0)
    (sep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → |d| ≤ |x i-x j|)
    (parallel : ∀ i ∈ s, ∀ j ∈ s, d*(y i-y j) = e*(x i-x j)) :
    (s.card:ℝ) * (|d| * G + |e| * H) ≤ 4*H*G := by
  have vert (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (ne : i ≠ j) :
      |e| ≤ |y i-y j| := by
    have eq := congrArg abs (parallel i hi j hj)
    rw [abs_mul, abs_mul] at eq
    apply le_of_mul_le_mul_left _ (abs_pos.mpr dn)
    rw [eq, mul_comm |d|]
    exact mul_le_mul_of_nonneg_left (sep i hi j hj ne) (abs_nonneg _)
  have xbound := spaced_le hp horizontal (abs_nonneg _) bound sep
  have ybound := spaced_le gp vertical (abs_nonneg _) rise vert
  linarith only [mul_le_mul_of_nonneg_right xbound gp,mul_le_mul_of_nonneg_right ybound hp]

private theorem directions {d e : ℝ} (horizontal : Span s x H)
    (vertical : Span s y G) (cross : ∀ i ∈ s, ∀ j ∈ s,
      d*(y i-y j) ≠ e*(x i-x j) → 1/2 ≤ |d*(y i-y j) - e*(x i-x j)|)
    (many : ¬ OneLine s x y) (dn : d ≠ 0) (hp : 0 ≤ H) (gp : 0 ≤ G) :
    ((s.image fun i => d*y i-e*x i).card:ℝ) ≤ 4*(|d| * G + |e| * H) := by
  let v := fun i => d*y i-e*x i
  let l := s.image v
  have calc_v (i j : ι) : v i-v j = d*(y i-y j)-e*(x i-x j) := by unfold v; ring
  have span : Span l id (|d| * G+|e| * H) := by
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    change |v i-v j| ≤ _
    rw [calc_v]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (vertical i hi j hj) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (horizontal i hi j hj) (abs_nonneg _))
  have sep (a : ℝ) (ha : a ∈ l) (b : ℝ) (hb : b ∈ l) (ne : a ≠ b) :
      1/2 ≤ |id a-id b| := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    change 1/2 ≤ |v i-v j|
    rw [calc_v]
    apply cross i hi j hj
    exact fun eq => ne (sub_eq_zero.mp (by rw [calc_v,eq,sub_self]))
  have two : 1 < l.card := by
    by_contra! low
    apply many
    refine ⟨d,e,dn, fun i hi j hj => ?_⟩
    have eq := card_le_one.mp low _ (mem_image_of_mem v hi) _ (mem_image_of_mem v hj)
    exact sub_eq_zero.mp (by rw [← calc_v,eq,sub_self])
  have m : (2:ℝ) ≤ l.card := by exact_mod_cast two
  change (l.card:ℝ) ≤ _
  rcases spaced (by positivity) span sep with b | b
  · linarith
  · norm_num at b


/-- Either the points lie on one line or their number is at most
sixteen times the area of the containing rectangle. -/
theorem area_or_line (horizontal : Span s x H) (vertical : Span s y G)
    (hp : 0 ≤ H) (gp : 0 ≤ G) (inj : Set.InjOn x ↑s)
    (grid : DiscreteArea s x y) :
    (s.card:ℝ) ≤ 16*H*G ∨ OneLine s x y := by
  classical
  by_cases many : OneLine s x y
  · exact .inr many
  left
  let pairs := (s ×ˢ s).filter (fun z => z.1 ≠ z.2)
  have exists_pair : pairs.Nonempty := by
    by_contra empty
    apply many
    refine ⟨1,0,by norm_num, fun i hi j hj => ?_⟩
    have same : i = j := by
      by_contra ne
      exact empty ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ne⟩⟩
    rw [same,sub_self,sub_self,mul_zero,mul_zero]
  obtain ⟨⟨i,j⟩,hm,small⟩ := pairs.exists_min_image (fun z => |x z.1-x z.2|) exists_pair
  obtain ⟨pair,ne⟩ := mem_filter.mp hm
  obtain ⟨hi,hj⟩ := mem_product.mp pair
  let d := x i-x j
  let e := y i-y j
  have dn : d ≠ 0 := sub_ne_zero.mpr (fun eq => ne (inj hi hj eq))
  let v := fun r => d*y r-e*x r
  let l := s.image v
  let f := fun z => s.filter (fun i => v i = z)
  let B := |d| * G + |e| * H
  have cnt : (l.card:ℝ) ≤ 4*B := directions horizontal vertical
    (d := d) (e := e) (grid i hi j hj) many dn hp gp
  have bp : 0 < B := by
    have nz : l.Nonempty := ⟨v i,mem_image_of_mem v hi⟩
    have lt : (0:ℝ) < l.card := by exact_mod_cast card_pos.mpr nz
    linarith only [cnt,lt]
  have per (z : ℝ) : ((f z).card:ℝ)*B ≤ 4*H*G := by
    have sub : f z ⊆ s := filter_subset _ _
    apply line_count (x := x) (y := y)
      (fun r hr t ht => horizontal r (sub hr) t (sub ht))
      (fun r hr t ht => vertical r (sub hr) t (sub ht))
      hp gp (horizontal i hi j hj) (vertical i hi j hj) dn
    · intro r hr t ht ne
      exact small (r,t) (mem_filter.mpr ⟨mem_product.mpr ⟨sub hr,sub ht⟩,ne⟩)
    · intro r hr t ht
      have eq : d*y r-e*x r = d*y t-e*x t :=
        (mem_filter.mp hr).2.trans (mem_filter.mp ht).2.symm
      linarith only [eq]
  have total : (s.card:ℝ) = ∑ z ∈ l, ((f z).card:ℝ) := by
    exact_mod_cast card_eq_sum_card_image v s
  apply le_of_mul_le_mul_right _ bp
  rw [total,sum_mul]
  apply (sum_le_sum (fun z (_ : z ∈ l) => per z)).trans
  rw [sum_const, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right cnt (show 0 ≤ H*G by positivity)]


/-- Count distinct directions from the origin. Project onto the
segment joining the two intercepts of the line x/H + y/G = 1. -/
theorem direction_bound (hp : 0 < H) (gp : 0 < G)
    (box : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ H ∧ 0 < y i ∧ y i ≤ G)
    (area : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1/2 ≤ |x i*y j-y i*x j|) :
    (s.card:ℝ) ≤ 8*H*G+1 := by
  let z := fun i => G*x i + H*y i
  let f := fun i => G*x i / z i
  have pos (i : ι) (hi : i ∈ s) : 0 < z i := by
    obtain ⟨xlo,_,ylo,_⟩ := box i hi
    unfold z
    positivity
  have cap (i : ι) (hi : i ∈ s) : z i ≤ 2*H*G := by
    obtain ⟨_,xhi,_,yhi⟩ := box i hi
    unfold z
    linarith only [mul_le_mul_of_nonneg_left xhi gp.le,mul_le_mul_of_nonneg_left yhi hp.le]
  have unit (i : ι) (hi : i ∈ s) : 0 ≤ f i ∧ f i ≤ 1 := by
    obtain ⟨xlo,_,ylo,_⟩ := box i hi
    refine ⟨div_nonneg (by positivity) (pos i hi).le, ?_⟩
    exact (div_le_one (pos i hi)).mpr (le_add_of_nonneg_right (by positivity))
  have band : Span s f 1 := by
    intro i hi j hj
    rw [abs_le]
    constructor <;> linarith only [(unit i hi).1,(unit i hi).2,(unit j hj).1,(unit j hj).2]
  have apart (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) (ne : i ≠ j) :
      1 / (8*H*G) ≤ |f i-f j| := by
    have eq : f i-f j = H*G*(x i*y j-y i*x j) / (z i*z j) := by
      unfold f
      rw [div_sub_div _ _ (pos i hi).ne' (pos j hj).ne']
      unfold z
      ring
    rw [eq,abs_div,abs_mul,abs_of_pos (mul_pos hp gp),
      abs_of_pos (mul_pos (pos i hi) (pos j hj)),
      div_le_div_iff₀ (by positivity) (mul_pos (pos i hi) (pos j hj))]
    have upper := mul_le_mul (cap i hi) (cap j hj) (pos j hj).le (by positivity)
    have lower := mul_le_mul_of_nonneg_left (area i hi j hj ne)
      (show 0 ≤ 8*H^2*G^2 by positivity)
    linarith only [upper,lower]
  rcases spaced (by norm_num) band apart with h | h
  · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
    linarith
  · exact (not_le_of_gt (by positivity) h).elim

end Packing

end Periods
end ConjectureLab.Collatz
