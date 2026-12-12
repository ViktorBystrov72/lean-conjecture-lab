module

public import ConjectureLab.CollatzRunSpacing
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sparse exponents for early meetings

For fixed B, the positive exponents v with any competing odd-run arrival
costing 2^L at most B times 3^v have zero upper Banach density. The
bound is effective, uniform in the location of the interval and in
the run length k. Neither convergence nor eventual periodicity is assumed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
open Finset

/-- The exponent v indexes a divisibility class, not an individual start. -/
def EarlyRun (B v : ℕ) : Prop :=
  0 < v ∧ ∃ k L, RunArrival v k L ∧ 2 ^ L ≤ 3 ^ v * B

private noncomputable def cutRank (B D r p u : ℕ) : ℕ :=
  (p-r) / (D+1) + ⌊24 * (B : ℝ) ^ 2 * 8 ^ D * centered p u⌋₊

private theorem cutRank_increases {v w u B D r p q : ℕ}
    (left : RunCut v p u) (right : RunCut w q u)
    (lo : cutRatio v p ≤ B) (hi : cutRatio w q ≤ B)
    (base : r ≤ p) (lt : p < q) :
    cutRank B D r p u < cutRank B D r q u := by
  let C := 24 * (B : ℝ) ^ 2 * 8 ^ D
  have nonneg : 0 ≤ C := by dsimp only [C]; positivity
  unfold cutRank
  by_cases near : q ≤ p+D
  · have gap : 1 ≤ C * (centered q u - centered p u) := left.spacing right lo hi lt near
    have floor : ⌊C * centered p u⌋₊ + 1 ≤ ⌊C * centered q u⌋₊ := by
      apply Nat.le_floor
      rw [Nat.cast_add, Nat.cast_one]
      have ge := Nat.floor_le (mul_nonneg nonneg (centered_pos p u).le)
      linarith
    exact Nat.add_lt_add_of_le_of_lt (Nat.div_le_div_right (by omega)) floor
  · have far : (p-r) / (D+1) < (q-r) / (D+1) := by
      have le := Nat.div_le_div_right (c := D+1) (show p-r + (D+1) ≤ q-r by omega)
      rw [Nat.add_div_right _ (by omega)] at le
      omega
    have grow := Nat.floor_mono (mul_le_mul_of_nonneg_left (centered_mono lt.le u) nonneg)
    exact Nat.add_lt_add_of_lt_of_le far grow

private theorem cutRank_bound {v u B D r p N : ℕ} (cut : RunCut v p u)
    (cap : cutRatio v p ≤ B) (window : p ≤ r + (2*N + B)) :
    cutRank B D r p u < (2*N + B) / (D+1) + 48 * B ^ 3 * 8 ^ D := by
  have pos := cut.ratio_gt_one
  have top := (cut.centered_error cap).1
  have lim : 0 < (B : ℝ) := by linarith
  have mult : 0 < 24 * (B : ℝ) ^ 2 * 8 ^ D := by positivity
  apply Nat.add_lt_add_of_le_of_lt (Nat.div_le_div_right (by omega))
  rw [Nat.floor_lt (mul_pos mult (centered_pos p u)).le]
  push_cast
  calc
    _ < 24 * (B : ℝ) ^ 2 * 8 ^ D * (2 * B) :=
      mul_lt_mul_of_pos_left (by linarith) mult
    _ = _ := by ring


/-- Discount the cost of the leading j steps. If j is too short to
remove a factor 2^J, the strict slope inequality is stronger instead. -/
theorem EarlyRun.cut {v B J : ℕ} (early : EarlyRun (B * 2 ^ J) v)
    (budget : 3 ^ J ≤ 2 ^ J * B) :
    ∃ u p : ℕ, u < B ∧ RunCut v p u ∧ 2 ^ p ≤ 3 ^ v * B := by
  obtain ⟨pos, k, L, hit, cap⟩ := early
  obtain ⟨p, j, u, h, R, time, _, count, land, gap, tail, cost⟩ := run_clock_cut pos hit
  have cut : RunCut v p u := ⟨h, count, land.symm ▸ gap, land.symm ▸ tail.width⟩
  rw [time, Nat.add_comm j, pow_add] at cap cost
  have ratio : 2 ^ p ≤ 3 ^ v * B := by
    rcases le_total J j with le | le
    · rw [← Nat.mul_assoc] at cap
      exact Nat.le_of_mul_le_mul_right
        (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le)) cap)
        (Nat.pow_pos (by decide))
    · have small : 3 ^ j ≤ 2 ^ j * B := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
        rw [pow_add, pow_add, Nat.mul_right_comm (2 ^ j)] at budget
        exact Nat.le_of_mul_le_mul_right
          (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) d))
            budget) (Nat.pow_pos (by decide))
      rw [Nat.pow_add] at cost
      have lim := Nat.le_trans cost.le (Nat.mul_le_mul_left _ small)
      rw [Nat.mul_comm (2 ^ j), ← Nat.mul_assoc] at lim
      exact Nat.le_of_mul_le_mul_right lim (Nat.pow_pos (by decide))
  have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le cut.short ratio)
  exact ⟨u, p, by omega, cut, ratio⟩

private theorem cutWindow {v p u A N B r : ℕ} (cut : RunCut v p u)
    (small : 2 ^ p ≤ 3 ^ v * B) (first : 2 ^ r ≤ 3 ^ A) (next : 3 ^ A < 2 ^ (r+1))
    (low : A ≤ v) (high : v < A + N) :
    r ≤ p ∧ p ≤ r + (2*N + B) ∧ cutRatio v p ≤ B := by
  have one : 3 ^ v < 2 ^ p :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos u)) cut.short
  have bot : 2 ^ r ≤ 2 ^ p := le_trans first (le_trans
    (Nat.pow_le_pow_right (by decide) low) one.le)
  have top : 2 ^ p < 2 ^ (r + (2*N+B) + 1) := by
    calc
      _ ≤ 3 ^ (A+N) * 2 ^ B :=
        le_trans small (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) high.le)
          (Nat.lt_pow_self (by decide)).le)
      _ < 2 ^ (r+1) * 4 ^ N * 2 ^ B := by
        rw [Nat.pow_add 3]
        exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le
          (Nat.mul_lt_mul_of_pos_right next (Nat.pow_pos (by decide)))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) N))) (Nat.pow_pos (by decide))
      _ = _ := by
        rw [show 4 ^ N = (2 : ℕ) ^ (2*N) by rw [pow_mul]; rfl, ← pow_add, ← pow_add]
        congr 1
        omega
  refine ⟨(Nat.pow_le_pow_iff_right (by decide)).mp bot, ?_, ?_⟩
  · by_contra! big
    exact not_lt_of_ge (Nat.pow_le_pow_right (by decide) big) top
  · rw [cutRatio, div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast small


/-- An explicit bound for any selection of early exponents in any
interval. The parameters B,J control the time ratio and D controls the
tradeoff between the coefficient of N and the constant term. -/
theorem earlyRun_count {A N B J : ℕ} (D : ℕ) (budget : 3 ^ J ≤ 2 ^ J * B)
    (s : Finset ℕ)
    (hits : ∀ v ∈ s, A ≤ v ∧ v < A + N ∧ EarlyRun (B * 2 ^ J) v) :
    s.card ≤ B * ((2*N + B) / (D+1) + 48 * B ^ 3 * 8 ^ D) := by
  obtain ⟨r, first, next⟩ := exists_nat_pow_near
    (one_le_pow₀ (by decide : 1 ≤ (3 : ℕ)) (n := A)) (by decide : 1 < (2 : ℕ))
  have paths (v : ↥s) := (hits v.val v.property).2.2.cut budget
  choose u p small cuts caps using paths
  have windows (v : ↥s) :=
    cutWindow (cuts v) (caps v) first next (hits v.val v.property).1 (hits v.val v.property).2.1
  let M := (2*N + B) / (D+1) + 48 * B ^ 3 * 8 ^ D
  let mark := fun v : ↥s => (u v, cutRank B D r (p v) (u v))
  have inside : Set.MapsTo mark ↑s.attach ↑(range B ×ˢ range M) := by
    intro v _
    exact mem_product.mpr ⟨mem_range.mpr (small v),
      mem_range.mpr (cutRank_bound (cuts v) (windows v).2.2 (windows v).2.1)⟩
  have separated (v w : ↥s) (eq : mark v = mark w) : p w ≤ p v := by
    by_contra! lt
    have same : u w = u v := congrArg Prod.fst eq.symm
    have clash : cutRank B D r (p v) (u v) = cutRank B D r (p w) (u w) :=
      congrArg Prod.snd eq
    have right := cuts w
    rw [same] at right clash
    exact (cutRank_increases (D := D) (cuts v) right (windows v).2.2 (windows w).2.2
      (windows v).1 lt).ne clash
  have inj : Set.InjOn mark ↑s.attach := by
    intro v _ w _ eq
    have same : u w = u v := congrArg Prod.fst eq.symm
    have time := le_antisymm (separated v w eq) (separated w v eq.symm)
    have right := cuts w
    rw [time, same] at right
    exact Subtype.ext ((cuts v).unique right)
  have count := card_le_card_of_injOn mark inside inj
  simpa only [card_attach, card_product, card_range, M] using count

/-- The set of exponents giving a bounded time ratio has zero upper
Banach density. For every denominator q and all sufficiently long
intervals, its proportion is at most 1/q. -/
theorem earlyRun_zero_density (B q : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : ℕ, ∀ s : Finset ℕ,
      (∀ v ∈ s, A ≤ v ∧ v < A + N ∧ EarlyRun B v) → q * s.card ≤ N := by
  by_cases pos : 0 < B
  · let D := 4 * q * B
    let C := 48 * B ^ 3 * 8 ^ D
    refine ⟨B + 4 * q * B * C, fun N big A s hits => ?_⟩
    have bound := earlyRun_count (B := B) (J := 0) D (by simpa using (show 1 ≤ B from pos)) s
      (A := A) (N := N) (by simpa using hits)
    let m := (2*N + B) / (D+1)
    have floor : (D+1) * m ≤ 2*N + B := Nat.mul_div_le _ _
    have le : q * s.card ≤ q * (B * (m + C)) := Nat.mul_le_mul_left _ bound
    have bound4 : 4 * (q * s.card) ≤ 4 * N := by
      calc
        _ ≤ 4 * (q * (B * (m+C))) + m := Nat.le_trans (Nat.mul_le_mul_left 4 le)
          (Nat.le_add_right _ _)
        _ = (D+1) * m + 4 * q * B * C := by dsimp only [D]; ring
        _ ≤ 2*N + B + 4 * q * B * C := Nat.add_le_add_right floor _
        _ ≤ 4*N := by omega
    omega
  · refine ⟨0, fun N _ A s hits => ?_⟩
    have empty : s = ∅ := eq_empty_of_forall_notMem fun v hv => by
      obtain ⟨_, _, _, k, L, _, cap⟩ := hits v hv
      rw [show B = 0 by omega, Nat.mul_zero] at cap
      exact (not_lt_of_ge cap) (Nat.pow_pos (by decide))
    simp [empty]

end ConjectureLab.Collatz
