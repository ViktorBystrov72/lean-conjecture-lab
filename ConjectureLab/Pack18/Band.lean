module

public import ConjectureLab.Pack18.World
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The endpoint disjunction for two closed angular intervals -/
@[expose] public section
namespace ConjectureLab.Pack18.Angle

structure Band (a b t : ℝ) : Prop where
  low : 0 ≤ a
  ordered : a < b
  high : b ≤ 1
  mem : t ∈ Set.Icc a b

variable {a b c d t m x y : ℝ}

theorem Band.valid (h : Band a b t) : t ∈ Set.Icc (0:ℝ) 1 :=
  ⟨h.low.trans h.mem.1,h.mem.2.trans h.high⟩

theorem components (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 ≤ C t ∧ 0 ≤ S t := by
  have p : 0 < 1+t^2 := by positivity
  exact ⟨div_nonneg (by nlinarith only [ht.1,ht.2]) p.le,
    div_nonneg (mul_nonneg (by norm_num) ht.1) p.le⟩

theorem cosine_nonneg (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ cosine t m := by
  obtain ⟨a,b⟩ := components ht
  obtain ⟨c,d⟩ := components hm
  exact add_nonneg (mul_nonneg a c) (mul_nonneg b d)

theorem sine_nonneg (ht : 0 ≤ t) (le : t ≤ m) : 0 ≤ sine t m := by
  have hm := ht.trans le
  have h1 : 0 < 1+t^2 := by positivity
  have h2 : 0 < 1+m^2 := by positivity
  rw [show sine t m = 2*(m-t)*(1+t*m)/((1+t^2)*(1+m^2)) by
    unfold sine C S; field_simp; ring]
  have := sub_nonneg.mpr le
  positivity

theorem sine_nonpos (hm : 0 ≤ m) (le : m ≤ t) : sine t m ≤ 0 := by
  rw [show sine t m = -sine m t by unfold sine; ring]
  exact neg_nonpos.mpr (sine_nonneg hm le)

theorem Band.mix (band : Band a b t) :
    ∃ l r : ℝ, 0 ≤ l ∧ 0 ≤ r ∧ C t = l*C a + r*C b ∧ S t = l*S a + r*S b ∧
      1 ≤ l+r ∧ (l+r)*(1-(b-a)^2/2) ≤ 1 := by
  obtain ⟨l,r,hl,hr,hc,hs,one,cap⟩ := interpolation band.low band.ordered band.mem
  refine ⟨l,r,hl,hr,hc,hs,one,?_⟩
  nlinarith only [cap,mul_le_mul_of_nonneg_right one (sq_nonneg (b-a))]

theorem norm_mix {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hc : C t = l*C a + r*C b) (hs : S t = l*S a + r*S b) (x y : ℝ) :
    norm t x y ≤ l*norm a x y + r*norm b x y := by
  rw [norm_eq,norm_eq,norm_eq]
  have est (p q : ℝ) : |l*p + r*q| ≤ l*|p| + r*|q| := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hl,abs_of_nonneg hr]
  apply max_le
  · rw [show u t x y = l*u a x y + r*u b x y by unfold u; rw [hc,hs]; ring]
    exact (est _ _).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hl)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hr))
  · rw [show v t x y = l*v a x y + r*v b x y by unfold v; rw [hc,hs]; ring]
    exact (est _ _).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hl)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hr))

/-- When a fixed direction is outside a band, the same signed corner
    gives the support throughout that closed band, including at a tie. -/
theorem spread_mix (band : Band a b t) (hm : m ∈ Set.Icc (0:ℝ) 1)
    (outside : m ≤ a ∨ b ≤ m) {l r : ℝ}
    (hc : C t = l*C a + r*C b) (hs : S t = l*S a + r*S b) :
    spread t m = l*spread a m + r*spread b m := by
  have ha : a ∈ Set.Icc (0:ℝ) 1 := ⟨band.low,band.ordered.le.trans band.high⟩
  have hb : b ∈ Set.Icc (0:ℝ) 1 := ⟨band.low.trans band.ordered.le,band.high⟩
  unfold spread
  rw [abs_of_nonneg (cosine_nonneg band.valid hm),abs_of_nonneg (cosine_nonneg ha hm),
      abs_of_nonneg (cosine_nonneg hb hm)]
  rcases outside with h | h
  · rw [abs_of_nonpos (sine_nonpos hm.1 (h.trans band.mem.1)),
        abs_of_nonpos (sine_nonpos hm.1 h),
        abs_of_nonpos (sine_nonpos hm.1 (h.trans band.ordered.le))]
    unfold cosine sine
    rw [hc,hs]
    ring
  · rw [abs_of_nonneg (sine_nonneg band.valid.1 (band.mem.2.trans h)),
        abs_of_nonneg (sine_nonneg ha.1 (band.ordered.le.trans h)),
        abs_of_nonneg (sine_nonneg hb.1 h)]
    unfold cosine sine
    rw [hc,hs]
    ring

theorem spread_min (band : Band c d m) (he : t ∈ Set.Icc (0:ℝ) 1)
    (outside : t ≤ c ∨ d ≤ t) :
    min (spread t c) (spread t d) ≤ spread t m := by
  obtain ⟨l,r,hl,hr,hc,hs,one,_⟩ := band.mix
  rw [spread_comm t m,spread_mix band he outside hc hs,spread_comm c t,spread_comm d t]
  have nn : 0 ≤ min (spread t c) (spread t d) :=
    le_trans zero_le_one (le_min (one_le_spread t c) (one_le_spread t d))
  apply (le_mul_of_one_le_left nn one).trans
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hl)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hr)

noncomputable def discount (a b : ℝ) := 1 - (b-a)^2/2

private theorem strict_mix {l r u v U V : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    (one : 1 ≤ l+r) (hu : u < U) (hv : v < V) :
    l*u + r*v < l*U + r*V := by
  rcases hl.eq_or_lt with h|h
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le hl)
      (mul_lt_mul_of_pos_left hv (by linarith only [h,one]))
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hu h)
      (mul_le_mul_of_nonneg_left hv.le hr)

theorem norm_endpoint (band : Band a b t) {z : ℝ} (hz : 0 ≤ z)
    (sep : z ≤ norm t x y) :
    z*discount a b ≤ norm a x y ∨ z*discount a b ≤ norm b x y := by
  obtain ⟨l,r,hl,hr,hc,hs,one,cap⟩ := band.mix
  by_contra! bad
  have strict := ((sep.trans (norm_mix hl hr hc hs x y)).trans_lt
    (strict_mix hl hr one bad.1 bad.2))
  unfold discount at strict
  linarith only [strict,mul_le_mul_of_nonneg_left cap hz]

/-- For disjoint angular interiors the other square's support is charged in
    full at the selected endpoint. Only the first half-side is discounted. -/
theorem separated_bands (first : Band a b t) (second : Band c d m)
    (order : b ≤ c ∨ d ≤ a) (sep : (1+spread t m)/2 ≤ norm t x y) :
    (discount a b + min (spread a c) (spread a d))/2 ≤ norm a x y ∨
    (discount a b + min (spread b c) (spread b d))/2 ≤ norm b x y := by
  have ha : a ∈ Set.Icc (0:ℝ) 1 := ⟨first.low,first.ordered.le.trans first.high⟩
  have hb : b ∈ Set.Icc (0:ℝ) 1 := ⟨first.low.trans first.ordered.le,first.high⟩
  have aout : a ≤ c ∨ d ≤ a := order.imp_left (first.ordered.le.trans ·)
  have bout : b ≤ c ∨ d ≤ b := order.imp_right (·.trans first.ordered.le)
  have mout : m ≤ a ∨ b ≤ m := order.symm.imp (second.mem.2.trans ·) (·.trans second.mem.1)
  obtain ⟨l,r,hl,hr,hc,hs,one,cap⟩ := first.mix
  rw [spread_mix first second.valid mout hc hs] at sep
  by_contra! bad
  have low : norm a x y < (discount a b + spread a m)/2 :=
    lt_of_lt_of_le bad.1 (by linarith only [spread_min second ha aout])
  have high : norm b x y < (discount a b + spread b m)/2 :=
    lt_of_lt_of_le bad.2 (by linarith only [spread_min second hb bout])
  have strict := (sep.trans (norm_mix hl hr hc hs x y)).trans_lt
    (strict_mix hl hr one low high)
  unfold discount at strict
  linarith only [strict,cap]

/-- For overlapping bands the inscribed disk bound always applies. -/
theorem overlapping_bands (first : Band a b t) (sep : (1+spread t m)/2 ≤ norm t x y) :
    discount a b ≤ norm a x y ∨ discount a b ≤ norm b x y := by
  have low : 1 ≤ norm t x y := by linarith only [one_le_spread t m,sep]
  simpa only [one_mul] using norm_endpoint first zero_le_one low

end ConjectureLab.Pack18.Angle
