module

public import ConjectureLab.Pack18.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Signed projections at the two ends of an angular interval -/
@[expose] public section
namespace ConjectureLab.Pack18.Angle

noncomputable def signed (z : Nat) (t x y : ℝ) : ℝ :=
  match z with
  | 0 => u t x y
  | 1 => v t x y
  | 2 => -u t x y
  | _ => -v t x y

theorem signed_le (z : Nat) (t x y : ℝ) : signed z t x y ≤ norm t x y := by
  rw [norm_eq]
  match z with
  | 0 => exact le_max_of_le_left (le_abs_self _)
  | 1 => exact le_max_of_le_right (le_abs_self _)
  | 2 => exact le_max_of_le_left (neg_le_abs _)
  | _+3 => exact le_max_of_le_right (neg_le_abs _)

theorem norm_signed (t x y : ℝ) : ∃ z, z < 4 ∧ norm t x y = signed z t x y := by
  rw [norm_eq]
  rcases le_total |v t x y| |u t x y| with h|h
  · rw [max_eq_left h]
    rcases le_total 0 (u t x y) with h|h
    · exact ⟨0,by decide,abs_of_nonneg h⟩
    · exact ⟨2,by decide,abs_of_nonpos h⟩
  · rw [max_eq_right h]
    rcases le_total 0 (v t x y) with h|h
    · exact ⟨1,by decide,abs_of_nonneg h⟩
    · exact ⟨3,by decide,abs_of_nonpos h⟩

theorem signed_sub (z : Nat) (t x y X Y : ℝ) :
    signed z t (x-X) (y-Y) = signed z t x y - signed z t X Y := by
  match z with
  | 0 | 1 | 2 | _+3 => simp only [signed,u,v]; ring

theorem signed_scale (z : Nat) (t x y d : ℝ) :
    signed z t (d*x) (d*y) = d*signed z t x y := by
  match z with
  | 0 | 1 | 2 | _+3 => simp only [signed,u,v]; ring

theorem signed_mix {a b t l r : ℝ} (hc : C t = l*C a+r*C b) (hs : S t = l*S a+r*S b)
    (z : Nat) (x y : ℝ) :
    signed z t x y = l*signed z a x y + r*signed z b x y := by
  match z with
  | 0 | 1 | 2 | _+3 => simp only [signed,u,v,hc,hs]; ring

theorem norm_scale {d : ℝ} (hd : 0 ≤ d) (t x y : ℝ) :
    norm t (d*x) (d*y) = d*norm t x y := by
  apply le_antisymm
  · obtain ⟨z,_,e⟩ := norm_signed t (d*x) (d*y)
    rw [e,signed_scale]
    exact mul_le_mul_of_nonneg_left (signed_le _ _ _ _) hd
  · obtain ⟨z,_,e⟩ := norm_signed t x y
    rw [e,← signed_scale]
    exact signed_le _ _ _ _

theorem nearest_endpoint {a b t x y X Y : ℝ} (h : Band a b t)
    (near : norm t x y ≤ norm t X Y) (z : Nat) :
    signed z a x y ≤ norm a X Y ∨ signed z b x y ≤ norm b X Y := by
  obtain ⟨l,r,hl,hr,hc,hs,one,_⟩ := h.mix
  have bound := (signed_le z t x y).trans (near.trans (norm_mix hl hr hc hs X Y))
  rw [signed_mix hc hs] at bound
  by_contra! H
  rcases hl.eq_or_lt with h|h
  · have pos : 0 < r := by linarith only [one,h]
    linarith only [bound,mul_lt_mul_of_pos_left H.2 pos,mul_le_mul_of_nonneg_left H.1.le hl]
  · linarith only [bound,mul_lt_mul_of_pos_left H.1 h,mul_le_mul_of_nonneg_left H.2.le hr]

theorem own_midpoint {a b t x y : ℝ} (h : Band a b t) (small : norm t x y ≤ 1/2) :
    norm ((a+b)/2) x y ≤ (1+(b-a))/2 := by
  have pos : 0 ≤ (a+b)/2 := by linarith only [h.low,h.ordered]
  have near : 2*|(a+b)/2-t| ≤ b-a := by
    rw [show ∀ x y : ℝ, 2*x ≤ y ↔ x ≤ y/2 by intros; constructor <;> intro <;> linarith,
      abs_le]
    constructor <;> linarith only [h.mem.1,h.mem.2]
  rw [norm_eq,max_le_iff] at small ⊢
  simpa only [mul_one_div] using frame_change pos h.valid.1 near small.1 small.2

theorem wall_minimum {a b t : ℝ} (h : Band a b t) :
    min (C a+S a) (C b+S b) ≤ C t + S t := by
  obtain ⟨l,r,hl,hr,hc,hs,one,_⟩ := h.mix
  obtain ⟨ca,sa⟩ := components (show a ∈ Set.Icc (0:ℝ) 1 from
    ⟨h.low,h.ordered.le.trans h.high⟩)
  obtain ⟨cb,sb⟩ := components (show b ∈ Set.Icc (0:ℝ) 1 from
    ⟨h.low.trans h.ordered.le,h.high⟩)
  apply (le_mul_of_one_le_left (le_min (add_nonneg ca sa) (add_nonneg cb sb)) one).trans
  rw [add_mul,hc,hs]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hl)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hr))
  exact le_of_eq (by ring)

end ConjectureLab.Pack18.Angle
