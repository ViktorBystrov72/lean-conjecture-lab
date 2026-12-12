module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Error estimates for the distant-turn grid

The rotation estimate treats material differences as imaginary quaternions.
The wall tests handle arbitrary index types, including all points of a solid.
The series theorem takes the two finite bounds and the refinement inequality
as hypotheses. The construction of the graphs is in REMOTE_GRID.md.
-/

@[expose] public section

namespace OrourkeSofa.RemoteGrid

open Filter Topology
open scoped Quaternion

noncomputable section

def direction (q : ℍ) : ℍ := ‖q‖⁻¹ • q

lemma direction_norm {q : ℍ} (hq : 0 < ‖q‖) : ‖direction q‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq),
    inv_mul_cancel₀ hq.ne']

/-- Radial projection, with no loss of a factor of two. -/
lemma direction_identity {q r : ℍ} (hq : 0 < ‖q‖) (hr : 0 < ‖r‖) :
    ‖q - r‖ ^ 2 = (‖q‖ - ‖r‖) ^ 2 + ‖q‖ * ‖r‖ * ‖direction q - direction r‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, direction_norm hq, direction_norm hr,
    direction, direction, real_inner_smul_left, real_inner_smul_right]
  field_simp
  ring

theorem direction_lipschitz {q r : ℍ} {m : ℝ} (hm : 0 < m)
    (hq : m ≤ ‖q‖) (hr : m ≤ ‖r‖) : ‖direction q - direction r‖ ≤ ‖q - r‖ / m := by
  apply (le_div_iff₀ hm).mpr
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, direction_identity (hm.trans_le hq) (hm.trans_le hr), mul_comm _ (m ^ 2)]
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [sq]
  exact mul_le_mul hq hr hm.le (norm_nonneg _)

def turn (q w : ℍ) : ℍ := direction q * w * star (direction q)

lemma turn_preserves {q : ℍ} (hq : 0 < ‖q‖) (w v : ℍ) :
    ‖turn q w - turn q v‖ = ‖w - v‖ := by
  rw [turn, turn, ← sub_mul, ← mul_sub, norm_mul, norm_mul, Quaternion.norm_star,
    direction_norm hq, one_mul, mul_one]

lemma conjugate_difference {u v : ℍ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (w : ℍ) :
    ‖u * w * star u - v * w * star v‖ ≤ 2 * ‖u - v‖ * ‖w‖ := by
  have h := norm_add_le ((u - v) * w * star u) (v * w * star (u - v))
  rw [sub_mul, sub_mul, star_sub, mul_sub, sub_add_sub_cancel] at h
  rw [← sub_mul, ← sub_mul, ← mul_sub, ← star_sub, norm_mul, norm_mul,
      norm_mul, norm_mul, Quaternion.norm_star, Quaternion.norm_star, hu, hv] at h
  exact h.trans (by ring_nf; exact le_rfl)

/-- The error caused by changing both the rotation and the material pair. -/
theorem pair_difference {q r : ℍ} {m : ℝ} (hm : 0 < m)
    (hq : m ≤ ‖q‖) (hr : m ≤ ‖r‖) (w v : ℍ) :
    ‖turn q w - turn r v‖ ≤ ‖w - v‖ + 2 * (‖q - r‖ / m) * ‖v‖ := by
  have h := norm_add_le (turn q w - turn q v) (turn q v - turn r v)
  rw [sub_add_sub_cancel, turn_preserves (hm.trans_le hq)] at h
  refine h.trans (add_le_add le_rfl ?_)
  refine (conjugate_difference (direction_norm (hm.trans_le hq))
    (direction_norm (hm.trans_le hr)) v).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (direction_lipschitz hm hq hr) (by norm_num))
    (norm_nonneg _)

lemma grid_constant : Real.sqrt 3 + Real.sqrt 3 * Real.sqrt 38 / 40 < 2 := by
  have h₃ : Real.sqrt 3 < 1733 / 1000 := by
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h₁ : Real.sqrt (3 * 38) < 267 / 25 := by
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at h₁
  linarith

/-- Use t = 1 for a cell and t = 1/2 for a fine center relative to its parent. -/
theorem grid_pair_error {q r w v : ℍ} {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t)
    (hq : 80 * n ≤ ‖q‖) (hr : 80 * n ≤ ‖r‖)
    (hc : ‖q - r‖ ≤ t * Real.sqrt 3) (hv : ‖v‖ ≤ Real.sqrt 38)
    (hp : ‖w - v‖ ≤ t * Real.sqrt 3 / n) :
    ‖turn q w - turn r v‖ ≤ t * 2 / n := by
  have hm : 0 < 80 * n := by positivity
  calc
    _ ≤ ‖w - v‖ + 2 * (‖q - r‖ / (80 * n)) * ‖v‖ := pair_difference hm hq hr w v
    _ ≤ t * Real.sqrt 3 / n + 2 * (t * Real.sqrt 3 / (80 * n)) * Real.sqrt 38 :=
      add_le_add hp (mul_le_mul
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hm.le) (by norm_num))
        hv (norm_nonneg _) (by positivity))
    _ = t * (Real.sqrt 3 + Real.sqrt 3 * Real.sqrt 38 / 40) / n := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left grid_constant.le ht) hn.le

/-- Each signed coordinate is bounded by the norm, including after
subtracting two material differences. -/
theorem imag_le_norm (q : ℍ) :
    |q.imI| ≤ ‖q‖ ∧ |q.imJ| ≤ ‖q‖ ∧ |q.imK| ≤ ‖q‖ := by
  have h : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  refine ⟨abs_le_of_sq_le_sq ?_ (norm_nonneg _), abs_le_of_sq_le_sq ?_ (norm_nonneg _),
    abs_le_of_sq_le_sq ?_ (norm_nonneg _)⟩ <;> nlinarith [sq_nonneg q.re,
      sq_nonneg q.imI, sq_nonneg q.imJ, sq_nonneg q.imK]

/-! ## Transferring the rotation tests -/

variable {I J : Type*}

/-- All signed differences of a coordinate in the target are controlled by
the corresponding source differences. The map need not be injective. -/
def Controls (f : J → I) (e : ℝ) (x : I → ℝ) (x' : J → ℝ) : Prop :=
  ∀ i j, x' i - x' j ≤ x (f i) - x (f j) + e

def Slab (w : ℝ) (z : I → ℝ) : Prop := ∀ i j, z i - z j ≤ w

def Lower (w : ℝ) (x y z : I → ℝ) : Prop :=
  Slab w z ∧ ∀ i j k, x j - x i ≤ w ∨ y i - y k ≤ w

def Upper (w : ℝ) (x y z : I → ℝ) : Prop :=
  Slab w x ∧ ∀ i j k, z i - z j ≤ w ∨ y k - y i ≤ w

variable {f : J → I} {w e : ℝ} {x y z : I → ℝ} {x' y' z' : J → ℝ}

lemma slab_transfer (h : Slab w z) (hz : Controls f e z z') :
    Slab (w + e) z' :=
  fun i j => (hz i j).trans (add_le_add_left (h (f i) (f j)) e)

theorem lower_transfer (h : Lower w x y z)
    (hx : Controls f e x x') (hy : Controls f e y y') (hz : Controls f e z z') :
    Lower (w + e) x' y' z' := by
  refine ⟨slab_transfer h.1 hz, ?_⟩
  intro i j k
  rcases h.2 (f i) (f j) (f k) with h₁ | h₂
  · exact Or.inl ((hx j i).trans (add_le_add_left h₁ e))
  · exact Or.inr ((hy i k).trans (add_le_add_left h₂ e))

theorem upper_transfer (h : Upper w x y z)
    (hx : Controls f e x x') (hy : Controls f e y y') (hz : Controls f e z z') :
    Upper (w + e) x' y' z' := by
  refine ⟨slab_transfer h.1 hx, ?_⟩
  intro i j k
  rcases h.2 (f i) (f j) (f k) with h₁ | h₂
  · exact Or.inl ((hz i j).trans (add_le_add_left h₁ e))
  · exact Or.inr ((hy k i).trans (add_le_add_left h₂ e))

theorem both_iff : Lower w x y z ∧ Upper w x y z ↔ Slab w x ∧ Slab w z := by
  constructor
  · exact fun h => ⟨h.2.1, h.1.1⟩
  · rintro ⟨hx,hz⟩
    exact ⟨⟨hz, fun i j _ => Or.inl (hx j i)⟩, ⟨hx, fun i j _ => Or.inl (hz i j)⟩⟩

/-- The lower wedge can use two independent witnesses. -/
theorem lower_support (a b : I) (ha : ∀ i, x i ≤ x a) (hb : ∀ i, y b ≤ y i) :
    Lower w x y z ↔ Slab w z ∧ ∀ i, x a - x i ≤ w ∨ y i - y b ≤ w := by
  constructor
  · exact fun h => ⟨h.1, fun i => h.2 i a b⟩
  · rintro ⟨hz,h⟩
    refine ⟨hz, ?_⟩
    intro i j k
    rcases h i with h₁ | h₂
    · exact Or.inl ((sub_le_sub_right (ha j) _).trans h₁)
    · exact Or.inr ((sub_le_sub_left (hb k) _).trans h₂)

theorem upper_support (a b : I) (ha : ∀ i, z a ≤ z i) (hb : ∀ i, y i ≤ y b) :
    Upper w x y z ↔ Slab w x ∧ ∀ i, z i - z a ≤ w ∨ y b - y i ≤ w := by
  constructor
  · exact fun h => ⟨h.1, fun i => h.2 i a b⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx, ?_⟩
    intro i j k
    rcases h i with h₁ | h₂
    · exact Or.inl ((sub_le_sub_left (ha j) _).trans h₁)
    · exact Or.inr ((sub_le_sub_right (hb k) _).trans h₂)

theorem shrink {n : ℝ} (hn : 0 < n) {a b : ℝ} (h : a - b ≤ 1 + 2/n + 2/n) :
    n / (n+4) * a - n / (n+4) * b ≤ 1 := by
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ n / (n+4))).trans ?_
  field_simp
  exact le_of_eq (by ring)

theorem parent_tolerance {n : ℝ} (hn : 0 < n) :
    (1 + 2 / (2*n)) + ((1:ℝ)/2) * 2 / n = 1 + 2 / n := by
  field_simp
  ring

/-! ## From finite bounds to the exact series -/

lemma enclosure_gap {n a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (hmax : a ≤ 6 * n ^ 3) :
    a / n^3 - a / (n+4)^3 ≤ 72 / n := by
  have h : 1 - n^3 / (n+4)^3 ≤ 12 / n := by
    field_simp
    nlinarith [sq_nonneg n]
  calc
    _ = a / n^3 * (1 - n^3 / (n+4)^3) := by field_simp
    _ ≤ a / n^3 * (12 / n) := mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 6 * (12 / n) := mul_le_mul_of_nonneg_right
      ((div_le_iff₀ (by positivity : 0 < n^3)).mpr hmax) (by positivity)
    _ = _ := by ring

/-- A k is the integer at mesh 1 / 2^k. -/
def outer (A : ℕ → ℕ) (k : ℕ) : ℝ := A k / ((2:ℝ)^k)^3
def innerVolume (A : ℕ → ℕ) (k : ℕ) : ℝ := A k / ((2:ℝ)^k + 4)^3
def deficit (A : ℕ → ℕ) (k : ℕ) : ℕ := 8 * A k - A (k+1)
def term (A : ℕ → ℕ) (k : ℕ) : ℝ := deficit A k / (8:ℝ)^(k+1)

lemma outer_step (A : ℕ → ℕ) (hr : ∀ k, A (k+1) ≤ 8 * A k) (k : ℕ) :
    term A k = outer A k - outer A (k+1) := by
  have he : (8:ℝ)^k = ((2:ℝ)^k)^3 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  unfold term deficit outer
  rw [Nat.cast_sub (hr k), Nat.cast_mul, Nat.cast_ofNat, pow_succ, he, pow_succ]
  field_simp
  ring

lemma partial_sum (A : ℕ → ℕ) (ha : A 0 = 6) (hr : ∀ k, A (k+1) ≤ 8 * A k) (k : ℕ) :
    (∑ i ∈ Finset.range k, term A i) = 6 - outer A k := by
  simp_rw [outer_step A hr]
  rw [Finset.sum_range_sub']
  simp [outer, ha]

/-- Only the two *finite* bounds enter the error estimate. -/
theorem two_errors (A : ℕ → ℕ) (V : ℝ) (k : ℕ)
    (hcap : A k ≤ 6 * ((2:ℕ)^k)^3) (hl : innerVolume A k ≤ V) (hu : V ≤ outer A k) :
    outer A k - V ≤ 72 / 2^k ∧ V - innerVolume A k ≤ 72 / 2^k := by
  have h : (A k : ℝ) ≤ 6 * ((2:ℝ)^k)^3 := by exact_mod_cast hcap
  have hgap : outer A k - innerVolume A k ≤ 72 / 2^k :=
    enclosure_gap (by positivity) (by positivity) h
  constructor <;> linarith

/-- If each finite upper bound covers *all* passing volumes and each
scaled witness is a passing volume, the series gives the supremum.
No path convergence or attainment assumption occurs. -/
theorem series (A : ℕ → ℕ) (volumes : Set ℝ)
    (ha : A 0 = 6) (hr : ∀ k, A (k+1) ≤ 8 * A k)
    (hcap : ∀ k, A k ≤ 6 * ((2:ℕ)^k)^3)
    (hcover : ∀ k, ∀ v ∈ volumes, v ≤ outer A k)
    (hwitness : ∀ k, innerVolume A k ∈ volumes) :
    HasSum (term A) (6 - sSup volumes) ∧
      Tendsto (innerVolume A) atTop (𝓝 (sSup volumes)) ∧
      sSup volumes = 6 - ∑' k, term A k := by
  have hne : volumes.Nonempty := ⟨_, hwitness 0⟩
  have hb : BddAbove volumes := ⟨outer A 0, fun v hv => hcover 0 v hv⟩
  have hl (k : ℕ) : innerVolume A k ≤ sSup volumes := le_csSup hb (hwitness k)
  have hu (k : ℕ) : sSup volumes ≤ outer A k := csSup_le hne (hcover k)
  have herr (k : ℕ) := two_errors A (sSup volumes) k (hcap k) (hl k) (hu k)
  have hz : Tendsto (fun k : ℕ => (72:ℝ) / 2^k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop 72
  have hc := tendsto_const_nhds (x := sSup volumes) (f := (atTop : Filter ℕ))
  have hout : Tendsto (outer A) atTop (𝓝 (sSup volumes)) := by
    have hmax := hc.add hz
    rw [add_zero] at hmax
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hc hmax hu
      (fun k => sub_le_iff_le_add'.mp (herr k).1)
  have hin : Tendsto (innerVolume A) atTop (𝓝 (sSup volumes)) := by
    have hmin := hc.sub hz
    rw [sub_zero] at hmin
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hmin hc
      (fun k => sub_le_comm.mp (herr k).2) hl
  have hs : HasSum (term A) (6 - sSup volumes) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (by intro i; unfold term; positivity)]
    simp_rw [partial_sum A ha hr]
    exact tendsto_const_nhds.sub hout
  exact ⟨hs, hin, by rw [hs.tsum_eq]; ring⟩

end
end OrourkeSofa.RemoteGrid
