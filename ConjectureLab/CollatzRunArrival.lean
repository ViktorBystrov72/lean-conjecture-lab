module

public import ConjectureLab.CollatzMersenne

/-!
# Competing arrivals anywhere in an odd run

Fix v > 0 and allow the original start to range over multiples of 3^v
congruent to -1 modulo 2^k. Compare a k-step prefix with a path of length
k + L from a smaller number. A low-digit path, a tail meeting independent
of the original start, and one strict inequality give an exact test.
-/

@[expose] public section
namespace ConjectureLab.Collatz

theorem oddSteps_run {n k : Nat} (run : 2 ^ k ∣ n + 1) : oddSteps k n = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    obtain ⟨w, hw⟩ := run
    rw [Nat.pow_succ, Nat.mul_right_comm] at hw
    have odd : n % 2 = 1 := by omega
    have next : 2 ^ k ∣ shortcut n + 1 := by
      refine ⟨w * 3, ?_⟩
      rw [← Nat.mul_assoc]
      simp [shortcut, odd]
      omega
    simp [oddSteps, odd, ih next]

/-- A fixed-size tail can be tested on the least representative 2^k - 1.
The parameter h counts the even steps of the competing tail. -/
def RunTail (k h R : Nat) : Prop :=
  let n := 2 ^ k - 1
  oddSteps k (3 ^ h * n + R) + h = k ∧
    orbit shortcut k (3 ^ h * n + R) = orbit shortcut k n

private theorem tail_translate {k h R n t : Nat} (run : 2 ^ k ∣ n + 1)
    (count : oddSteps k (3 ^ h * n + R) + h = k) :
    let n' := 2 ^ k * t + n
    oddSteps k (3 ^ h * n' + R) + h = k ∧
    (orbit shortcut k (3 ^ h * n' + R) = orbit shortcut k n' ↔
     orbit shortcut k (3 ^ h * n + R) = orbit shortcut k n) := by
  dsimp only
  rw [Nat.mul_add, Nat.mul_left_comm (3 ^ h), Nat.add_assoc, oddSteps_affine,
    orbit_shortcut_affine, ← Nat.mul_assoc, ← Nat.pow_add, count,
    orbit_shortcut_affine, oddSteps_run run]
  exact ⟨rfl, Nat.add_right_inj⟩

theorem runTail_iff {n k h R : Nat} (run : 2 ^ k ∣ n + 1) :
    RunTail k h R ↔ oddSteps k (3 ^ h * n + R) + h = k ∧
      orbit shortcut k (3 ^ h * n + R) = orbit shortcut k n := by
  have pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have base : 2 ^ k ∣ 2 ^ k - 1 + 1 := by rw [Nat.sub_add_cancel pos]; exact Nat.dvd_refl _
  obtain ⟨t, form⟩ : ∃ t, n = 2 ^ k * t + (2 ^ k - 1) := by
    obtain ⟨t, ht⟩ := run
    cases t with
    | zero => simp at ht
    | succ t =>
      rw [Nat.mul_succ] at ht
      exact ⟨t, by omega⟩
  rw [form]
  unfold RunTail
  dsimp only
  constructor
  · rintro ⟨count, eq⟩
    have h := tail_translate (R := R) (t := t) base count
    exact ⟨h.1, h.2.mpr eq⟩
  · rintro ⟨count, eq⟩
    rw [Nat.mul_add, Nat.mul_left_comm (3 ^ h), Nat.add_assoc, oddSteps_affine] at count
    exact ⟨count, (tail_translate (R := R) (t := t) base count).2.mp eq⟩


/-- There is a strict one-unit gap below the upper edge. Equality at
that edge would force an all-odd competing tail and hence a visit to n. -/
theorem run_tail_cut {n m k L : Nat} (run : 2 ^ k ∣ n + 1) (tri : 3 ∣ n)
    (lt : m < n) (meet : orbit shortcut (L + k) m = orbit shortcut k n) :
    ∃ h R, R + 1 < 3 ^ h ∧ RunTail k h R ∧
      orbit shortcut L m = 3 ^ h * n + R := by
  let x := orbit shortcut L m
  let a := oddSteps k x
  let h := k - a
  have count : a + h = k := Nat.add_sub_of_le (oddSteps_le k x)
  have eq : orbit shortcut k x = orbit shortcut k n := by
    rwa [shortcut_orbit_add] at meet
  have low : 3 ^ h * n ≤ x := by
    have le := meeting_odd_run_lower run eq.symm
    have pow : 3 ^ k = 3 ^ a * 3 ^ h := by rw [← Nat.pow_add, count]
    rw [pow, Nat.mul_assoc] at le
    exact Nat.le_of_mul_le_mul_left le (Nat.pow_pos (by decide))
  have high : x < 3 ^ h * (n + 1) := by
    have upper := shortcut_odd_run run
    rw [← eq] at upper
    have le := (shortcut_envelope k x).1
    have short : 3 ^ a * x < 3 ^ k * (n + 1) := by
      rw [← upper]
      exact Nat.lt_of_le_of_lt le (Nat.mul_lt_mul_of_pos_left
        (Nat.lt_succ_self _) (Nat.pow_pos (by decide)))
    have pow : 3 ^ k = 3 ^ a * 3 ^ h := by rw [← Nat.pow_add, count]
    rw [pow, Nat.mul_assoc] at short
    exact Nat.lt_of_mul_lt_mul_left short
  have edge : x + 1 ≠ 3 ^ h * (n + 1) := by
    intro same
    have runx : 2 ^ k ∣ x + 1 := same.symm ▸ Nat.dvd_trans run (Nat.dvd_mul_left _ _)
    have ha : a = k := oddSteps_run runx
    have hz : h = 0 := by omega
    rw [hz, Nat.pow_zero, Nat.one_mul] at same
    have := multiple_three_ancestor tri (show orbit shortcut L m = n from Nat.add_right_cancel same)
    omega
  obtain ⟨R, form⟩ := Nat.exists_eq_add_of_le low
  rw [Nat.mul_add, Nat.mul_one] at high edge
  refine ⟨h, R, by omega, (runTail_iff run).mpr ?_, form⟩
  rw [← form]
  exact ⟨count, eq⟩


/-- A path from below to the k-th image with L extra shortcut steps.
Both starts are quantified, and there is no first-hit constraint. -/
def RunArrival (v k L : Nat) : Prop :=
  ∃ n m : Nat, 2 ^ k ∣ n + 1 ∧ 3 ^ v ∣ n ∧ 0 < m ∧ m < n ∧
    orbit shortcut (L + k) m = orbit shortcut k n

/-- A path to a small R, with the terminal comparison tested just at
2^k - 1. All numerical parameters are bounded in terms of k and L. -/
def RunClock (v k L : Nat) : Prop :=
  ∃ p j u h R : Nat, L = j + p ∧ u < 2 ^ p ∧
    oddSteps p u = v + h ∧ orbit shortcut p u = R ∧
    R + 1 < 3 ^ h ∧ RunTail k h R ∧ 2 ^ L < 3 ^ (v + j)

/-- Cut at the last v+h odd decisions before the rival's k-step tail.
The leading j steps of the rival can be arbitrary. -/
theorem run_clock_cut {v k L : Nat} (hv : 0 < v) (hit : RunArrival v k L) :
    RunClock v k L := by
  obtain ⟨n, m, run, tri, _, lt, meet⟩ := hit
  have dvd3 : 3 ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 1 ≤ v from hv)) tri
  obtain ⟨h, R, gap, tail, form⟩ := run_tail_cut run dvd3 lt meet
  have count := ((runTail_iff run).mp tail).1
  rw [← form] at count
  have cost := meeting_odd_run_cost run tri lt meet.symm
  rw [oddSteps_add] at cost
  have plenty : v + h ≤ oddSteps L m := by omega
  obtain ⟨j, p, time, hp⟩ := oddSteps_suffix plenty
  let z := orbit shortcut j m
  change oddSteps p z = v + h at hp
  obtain ⟨q, hq⟩ := tri
  have land : orbit shortcut p z = 3 ^ (v+h) * q + R := by
    rw [time, shortcut_orbit_add, hq, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm h] at form
    exact form
  have small : R < 3 ^ (v+h) := Nat.lt_of_lt_of_le (by omega : R < 3 ^ h)
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨odds, rem, div⟩ := shortcut_digit_split p z
  rw [land, hp, Nat.mul_add_mod, Nat.mod_eq_of_lt small] at rem
  rw [land, hp, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt small,
    Nat.add_zero] at div
  refine ⟨p, j, z % 2 ^ p, h, R, time, Nat.mod_lt _ (Nat.pow_pos (by decide)),
    odds.trans hp, rem, gap, tail, ?_⟩
  have lo : 2 ^ p * q < z + 1 := by
    rw [← div]
    exact Nat.lt_succ_of_le (Nat.mul_div_le z _)
  have bound := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left lo (Nat.pow_pos (show 0 < 2 by decide) : 0 < 2 ^ j))
    (Nat.le_trans (shortcut_growth j m) (Nat.mul_le_mul_left _ (show m + 1 ≤ n from lt)))
  rw [hq, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← time,
    Nat.add_comm j v] at bound
  exact Nat.lt_of_mul_lt_mul_right bound


/-- Lift a low-digit path at a fixed cofactor, using an all-odd prefix. -/
theorem run_arrival_lift {v k p j q u h R : Nat}
    (run : 2 ^ k ∣ 3 ^ v * q + 1)
    (div : 3 ^ j ∣ 2 ^ p * q + u + 1)
    (big : 2 ^ j * (u + 1) < q) (large : 3 ^ j < q)
    (cost : 2 ^ (p + j) < 3 ^ (v + j))
    (count : oddSteps p u = v + h) (land : orbit shortcut p u = R)
    (tail : RunTail k h R) :
    ∃ m, 0 < m ∧ m < 3 ^ v * q ∧
      orbit shortcut (j + p + k) m = orbit shortcut k (3 ^ v * q) := by
  obtain ⟨m, pos, lt, eq⟩ := arrival_prefix div big large cost
  refine ⟨m, pos, lt, ?_⟩
  rw [shortcut_orbit_add (j + p), shortcut_orbit_add j, eq,
    orbit_shortcut_affine, count, land, Nat.add_comm v, Nat.pow_add, Nat.mul_assoc]
  exact ((runTail_iff run).mp tail).2

/-- Every feasible clock occurs on a full progression of exponents and
works inside odd runs of any specified minimum length. -/
theorem RunClock.mersenne {v k L : Nat} (hv : 0 < v) (clock : RunClock v k L) (B : Nat) :
    ∃ N P : Nat, B + k < N ∧ 0 < P ∧ ∀ w : Nat,
      let n := 2 ^ (N + P * w) - 1
      2 ^ k ∣ n + 1 ∧ 3 ^ v ∣ n ∧
        ∃ m, 0 < m ∧ m < n ∧ orbit shortcut (L + k) m = orbit shortcut k n := by
  obtain ⟨p, j, u, h, R, time, _, count, land, _, tail, cost⟩ := clock
  obtain ⟨N, hn, all⟩ := mersenne_residue hv p j u (B + k)
  refine ⟨N, 2 * 3 ^ (v+j-1), hn, Nat.mul_pos (by decide) (Nat.pow_pos (by decide)), ?_⟩
  intro w
  obtain ⟨q, eq, div, big, large⟩ := all w
  have run : 2 ^ k ∣ 3 ^ v * q + 1 := by
    rw [Nat.add_comm, ← eq]
    exact Nat.pow_dvd_pow _ (by omega)
  dsimp only
  rw [eq, Nat.add_comm 1, Nat.add_sub_cancel, time]
  rw [time, Nat.add_comm j] at cost
  exact ⟨run, Nat.dvd_mul_right _ _, run_arrival_lift run div big large cost count land tail⟩

/-- A finite criterion at any odd-run position, uniform in the starts. -/
theorem runArrival_iff {v k L : Nat} (hv : 0 < v) :
    RunArrival v k L ↔ RunClock v k L := by
  refine ⟨run_clock_cut hv, fun clock => ?_⟩
  obtain ⟨_, _, _, _, all⟩ := clock.mersenne hv 0
  obtain ⟨run, tri, m, pos, lt, eq⟩ := all 0
  exact ⟨_, m, run, tri, pos, lt, eq⟩


theorem RunClock.mono {v k L L' : Nat} (clock : RunClock v k L) (le : L ≤ L') :
    RunClock v k L' := by
  induction le with
  | refl => exact clock
  | step _ ih =>
    obtain ⟨p, j, u, h, R, time, small, count, land, gap, tail, cost⟩ := ih
    refine ⟨p, j+1, u, h, R, by omega, small, count, land, gap, tail, ?_⟩
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ]
    omega

/-- Both the original odd run and the allowed extra time can be increased,
provided we can choose new starts. The time difference stays L' exactly. -/
theorem RunArrival.mono {v k L k' L' : Nat} (hit : RunArrival v k L)
    (hv : 0 < v) (hk : k ≤ k') (hl : L ≤ L') : RunArrival v k' L' := by
  obtain ⟨N, P, large, _, all⟩ := ((run_clock_cut hv hit).mono hl).mersenne hv k'
  obtain ⟨_, tri, m, pos, lt, meet⟩ := all 0
  have extra := shortcut_meeting_advance meet (k' - k)
  rw [Nat.add_assoc, Nat.add_sub_of_le hk] at extra
  refine ⟨_, m, ?_, tri, pos, lt, extra⟩
  have h : 0 < 2 ^ (N + P * 0) := Nat.pow_pos (by decide)
  rw [Nat.sub_add_cancel h]
  exact Nat.pow_dvd_pow _ (by omega)

/-- The first odd-run image is the first shortcut image. -/
theorem runArrival_first (v L : Nat) :
    RunArrival v 1 L ↔ FirstImageArrival v (L + 1) := by
  simp only [RunArrival, FirstImageArrival, Nat.pow_one, orbit]
  have eq (n : Nat) : 2 ∣ n + 1 ↔ n % 2 = 1 := by omega
  simp only [eq]

end ConjectureLab.Collatz
