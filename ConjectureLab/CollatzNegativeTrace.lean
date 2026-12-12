module

public import ConjectureLab.CollatzRealTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Compression for a trace of negative rational branch values

We need a reciprocal bound for a second sign and an arbitrary fixed
denominator. Count finite words directly. A prescribed block of k bits
puts the unscaled numerator in one class modulo 2^k. The converse is
not needed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Bernstein
open Finset

/-- The magnitude y i of each numerator evolves as a negative
trajectory over the common denominator d. -/
def NegativeTrace (w : Word) (d : ℕ) (y : ℕ → ℕ) : Prop :=
  ∀ i k, 3 ^ ones (drop i w) k * y i =
    2 ^ k * y (i+k) + d * offset (drop i w) k

variable {w : Word} {d : ℕ} {y : ℕ → ℕ}

theorem negativeTrace_of_follow {x : ℝ}
    (scaled : ∀ i : ℕ, (y i : ℝ) = -(d : ℝ) * follow w i x) :
    NegativeTrace w d y := by
  intro i k
  have eq : (3 : ℝ) ^ ones (drop i w) k * y i =
      2 ^ k * (y (i+k) : ℝ) + d * (offset (drop i w) k : ℝ) := by
    rw [scaled i, scaled (i+k), follow_add]
    simp only [follow]
    field_simp
    ring
  exact_mod_cast eq

theorem prefix_eq {u v : Word} {k : ℕ} (h : ∀ r < k, u r = v r) :
    ones u k = ones v k ∧ offset u k = offset v k := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := ih (fun r hr => h r (by omega))
    simp only [ones, offset, a, b, h k (by omega), and_self]

theorem NegativeTrace.congr {i j k : ℕ} (trace : NegativeTrace w d y)
    (h : ∀ r < k, w (i+r) = w (j+r)) : y i ≡ y j [MOD 2 ^ k] := by
  obtain ⟨a, b⟩ := prefix_eq (u := drop i w) (v := drop j w) h
  have cop : Nat.Coprime (2 ^ k) (3 ^ ones (drop i w) k) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  apply Nat.ModEq.cancel_left_of_coprime cop
  rw [trace, a, b, trace]
  exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (2 ^ k) (y (i+k)))).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ (y (j+k)))).symm).add_right _

private theorem homogeneous_card (trace : NegativeTrace w d y) (inj : Function.Injective y)
    {s : Finset ℕ} {p B : ℕ} (small : ∀ i ∈ s, y i < 2 ^ p * B)
    (same : ∀ i ∈ s, ∀ j ∈ s, ∀ r < p, w (i+r) = w (j+r)) : s.card ≤ B := by
  rw [← card_range B]
  apply card_le_card_of_injOn (fun i => y i / 2 ^ p)
  · intro i hi
    apply mem_range.mpr
    change y i / 2 ^ p < B
    rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm B]
    exact small i hi
  · intro i hi j hj eq
    change y i / 2 ^ p = y j / 2 ^ p at eq
    have rem : y i % 2 ^ p = y j % 2 ^ p := trace.congr (same i hi j hj)
    apply inj
    rw [← Nat.mod_add_div (y i) (2 ^ p), ← Nat.mod_add_div (y j) (2 ^ p), eq, rem]

private theorem next_weight (w : Word) (i k : ℕ) :
    2 ^ ones (drop i w) (k+1) =
      (2 : ℕ) ^ (w i).toNat * 2 ^ ones (drop (i+1) w) k := by
  rw [Nat.add_comm k 1, ones_add, drop_add, pow_add]
  simp [ones, drop]

private theorem weight_bound (trace : NegativeTrace w d y) (inj : Function.Injective y)
    (k p B : ℕ) (s : Finset ℕ) (small : ∀ i ∈ s, y i < 2 ^ (p+k) * B)
    (same : ∀ i ∈ s, ∀ j ∈ s, ∀ r < p, w (i+r) = w (j+r)) :
    ∑ i ∈ s, (2 : ℕ) ^ ones (drop (i+p) w) k ≤ 3 ^ k * B := by
  induction k generalizing p s with
  | zero =>
    simpa [ones] using homogeneous_card trace inj (s := s) (p := p) (B := B) small same
  | succ k ih =>
    let f := fun i => w (i+p) = true
    have sub (g : ℕ → Prop) [DecidablePred g] (b : Bool)
        (const : ∀ i, g i → w (i+p) = b) :
        ∑ i ∈ s.filter g, (2 : ℕ) ^ ones (drop (i+p) w) (k+1) ≤
          2 ^ b.toNat * (3 ^ k * B) := by
      have bound := ih (p+1) (s.filter g)
        (fun i hi => by
          rw [show p+1+k = p+(k+1) by omega]
          exact small i (mem_filter.mp hi).1)
        (by
          intro i hi j hj r hr
          obtain ⟨si, gi⟩ := mem_filter.mp hi
          obtain ⟨sj, gj⟩ := mem_filter.mp hj
          by_cases lt : r < p
          · exact same i si j sj r lt
          · rw [show r = p by omega, const i gi, const j gj])
      apply le_trans _ (Nat.mul_le_mul_left (2 ^ b.toNat) bound)
      rw [mul_sum]
      apply le_of_eq
      apply sum_congr rfl
      intro i hi
      rw [next_weight, const i (mem_filter.mp hi).2, Nat.add_assoc]
    rw [← sum_filter_add_sum_filter_not s f]
    have a := sub f true (fun _ h => h)
    have b := sub (fun i => ¬f i) false (fun i h => Bool.eq_false_iff.mpr h)
    apply le_trans (Nat.add_le_add a b)
    rw [pow_succ]
    simp only [Bool.toNat_true, Bool.toNat_false, pow_zero, pow_one, one_mul]
    rw [mul_right_comm (3 ^ k)]
    omega

theorem NegativeTrace.compression (trace : NegativeTrace w d y) (inj : Function.Injective y)
    {k B : ℕ} (s : Finset ℕ) (small : ∀ i ∈ s, y i < 2 ^ k * B) (a : ℕ) :
    2 ^ a * s.card ≤ (2 ^ a * 3 ^ a + 3 ^ k) * B := by
  let p := fun i => ones (drop i w) k ≤ a
  have low : (s.filter p).card ≤ 3 ^ a * B := by
    rw [← card_range (3 ^ a * B)]
    apply card_le_card_of_injOn (fun i => y (i+k))
    · intro i hi
      obtain ⟨mem, le⟩ := mem_filter.mp hi
      have upper := Nat.mul_lt_mul_of_pos_left (small i mem)
        (show 0 < 3 ^ ones (drop i w) k by positivity)
      rw [trace i k, mul_left_comm] at upper
      apply mem_range.mpr
      apply lt_of_lt_of_le _ (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) le))
      exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) upper)
    · exact fun _ _ _ _ eq => Nat.add_right_cancel (inj eq)
  have weight : ∑ i ∈ s, (2 : ℕ) ^ ones (drop i w) k ≤ 3 ^ k * B := by
    exact weight_bound trace inj k 0 B s (by simpa using small) (by simp)
  have high : 2 ^ a * (s.filter (fun i => ¬p i)).card ≤ 3 ^ k * B := by
    calc
      _ = ∑ _i ∈ s.filter (fun i => ¬p i), 2 ^ a := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ s.filter (fun i => ¬p i), 2 ^ ones (drop i w) k := by
        apply sum_le_sum
        intro i hi
        have h : ¬ones (drop i w) k ≤ a := (mem_filter.mp hi).2
        exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ ∑ i ∈ s, 2 ^ ones (drop i w) k :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ ≤ _ := weight
  rw [← card_filter_add_card_filter_not (s := s) p, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ low) high

theorem NegativeTrace.sparse (trace : NegativeTrace w d y) (inj : Function.Injective y) :
    SparseTrace y := by
  intro r s small
  have sm : ∀ i ∈ s, y i < 2 ^ (5*r) * 32 := by
    rw [pow_mul]
    intro i hi
    exact (small i hi).trans_eq (pow_succ 32 r)
  have result := trace.compression inj s sm (3*r)
  rw [pow_mul, pow_mul, pow_mul, ← mul_pow] at result
  change 8 ^ r * s.card ≤ (216 ^ r + 243 ^ r) * 32 at result
  have := Nat.pow_le_pow_left (show 216 ≤ 243 by decide) r
  omega


theorem scaled_remainder {x : ℝ} {t : ℕ}
    (scale : (y t : ℝ) = -(d : ℝ) * follow w t x) :
    d * (value w t - x) = y t * (2 : ℝ) ^ t / 3 ^ ones w t := by
  rw [scale, follow, value]
  field_simp
  ring

theorem scaled_loss {x : ℝ} {t : ℕ} (pos : 0 < y t)
    (scale : (y t : ℝ) = -(d : ℝ) * follow w t x) :
    value w t - value w (t+1) ≤
      d * (value w t - x) * (1 / ((y t : ℝ) + 1)) := by
  have one : (1 : ℝ) ≤ y t := by exact_mod_cast (show 1 ≤ y t from pos)
  rw [value_step, sub_sub_cancel, scaled_remainder scale, ones]
  cases h : w t
  · simp only [Bool.toNat_false, Nat.cast_zero, zero_mul, zero_div]
    positivity
  · simp only [Bool.toNat_true, Nat.cast_one, one_mul, pow_succ]
    field_simp
    linarith

open Filter

/-- When all real states have a common denominator and are distinct,
the scaled remainder cannot vanish. On a sufficiently late tail the
total loss is strictly less than half the starting remainder. -/
theorem cannot_vanish {x : ℝ} (hd : 0 < d)
    (scaled : ∀ i : ℕ, (y i : ℝ) = -(d : ℝ) * follow w i x)
    (inj : Function.Injective y) : ¬HasValue w x := by
  intro conv
  have bound := (negativeTrace_of_follow scaled).sparse inj
  have geo := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (243/256 : ℝ) by norm_num) (by norm_num)
  have lim : Tendsto (fun r : ℕ => d * (1300 * (243/256 : ℝ) ^ r)) atTop (nhds 0) := by
    simpa using (geo.const_mul 1300).const_mul (d : ℝ)
  obtain ⟨r, hr⟩ := (lim.eventually (gt_mem_nhds (show (0 : ℝ) < 1/2 by norm_num))).exists
  obtain ⟨N, high⟩ := eventually_atTop.1 (inj.nat_tendsto_atTop.eventually
    (eventually_ge_atTop (32 ^ r)))
  have pos (i : ℕ) (hi : N ≤ i) : 0 < y i := lt_of_lt_of_le (by positivity) (high i hi)
  have gap : 0 < value w N - x := by
    have large : 0 < (d : ℝ) * (value w N - x) := by
      rw [scaled_remainder (scaled N)]
      have := pos N le_rfl
      positivity
    exact pos_of_mul_pos_right large (by positivity)
  have cv : Tendsto (value w) atTop (nhds x) := conv
  obtain ⟨L, close⟩ := eventually_atTop.1 (cv.eventually
    (gt_mem_nhds (show x < (value w N + x) / 2 by linarith)))
  let K := max N L
  have le : N ≤ K := le_max_left _ _
  have first (j : ℕ) (hj : N ≤ j) :
      value w N - value w j ≤ (d * (value w N - x)) *
        ∑ i ∈ Ico N j, (1 : ℝ) / (y i + (1 : ℝ)) := by
    induction hj with
    | refl => simp
    | @step i hi ih =>
      rw [sum_Ico_succ_top hi, mul_add]
      have loss := scaled_loss (pos i hi) (scaled i)
      have upper := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (antitone_value w hi) x)
          (Nat.cast_nonneg (α := ℝ) d))
        (show 0 ≤ (1 : ℝ) / ((y i : ℝ) + 1) by positivity)
      linarith
  have tail := bound.reciprocal_tail (d := r) (Ico N K)
    (fun i hi => high i (mem_Ico.mp hi).1)
  have half := mul_lt_mul_of_pos_left hr gap
  have total := (first K le).trans (mul_le_mul_of_nonneg_left tail (by positivity))
  have late : value w K < (value w N + x) / 2 := close K (le_max_right _ _)
  linarith


/-- The real orbit of an aperiodic word at its own Bernstein value
cannot stay on any fixed rational lattice. -/
theorem Aperiodic.no_lattice {x : ℝ} (aper : Aperiodic w) (conv : HasValue w x)
    (hd : 0 < d) (scaled : ∀ i : ℕ, (y i : ℝ) = -(d : ℝ) * follow w i x) : False := by
  obtain ⟨N, distinct⟩ := aper.eventually_distinct x
  have inj : Function.Injective (fun i => y (N+i)) := by
    intro i j eq
    have h : -(d : ℝ) * follow w (N+i) x = -(d : ℝ) * follow w (N+j) x := by
      rw [← scaled, ← scaled, show y (N+i) = y (N+j) from eq]
    have same := mul_left_cancel₀ (neg_ne_zero.mpr (by positivity) :
      -(d : ℝ) ≠ 0) h
    rcases lt_trichotomy i j with lt | same' | gt
    · exact (distinct (N+i) (by omega) (N+j) (by omega) same).elim
    · exact same'
    · exact (distinct (N+j) (by omega) (N+i) (by omega) same.symm).elim
  apply cannot_vanish (w := drop N w) (x := follow w N x) hd _ inj (conv.tail N)
  intro i
  rw [← follow_add]
  exact scaled _

end Bernstein
end ConjectureLab.Collatz
