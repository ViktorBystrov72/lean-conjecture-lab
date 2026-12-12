module

public import ConjectureLab.CollatzMeetings

/-!
# Arrivals at the first odd step

For odd starts divisible by 3^v, v positive, the existence of a smaller
visitor at the first shortcut image has an exact clock test. It uses only
shortcuts to 1 with a prescribed number of odd steps. The proof cuts the
competing path at its last v+1 odd steps, then lifts in the opposite direction.
-/

@[expose] public section
namespace ConjectureLab.Collatz

/-- The odd count ignores the high part of the start. -/
theorem oddSteps_affine (k q r : Nat) :
    oddSteps k (2 ^ k * q + r) = oddSteps k r := by
  induction k generalizing q r with
  | zero => rfl
  | succ k ih =>
    let t := 2 ^ k * q
    rw [Nat.pow_succ, Nat.mul_right_comm]
    have par : (t * 2 + r) % 2 = r % 2 := by omega
    change oddSteps (k + 1) (t * 2 + r) = _
    rw [oddSteps, oddSteps, par]
    by_cases even : r % 2 = 0
    · have h : shortcut (t * 2 + r) = t + shortcut r := by
        simp [shortcut, par, even]
        omega
      rw [h, show t = 2 ^ k * q from rfl, ih]
    · have h : shortcut (t * 2 + r) = 2 ^ k * (q * 3) + shortcut r := by
        rw [← Nat.mul_assoc]
        change _ = t * 3 + shortcut r
        simp [shortcut, par, even]
        omega
      rw [h, ih]

/-- On removing the high binary digits, the endpoint loses exactly its
high ternary digits. The ternary width is the number of odd steps. -/
theorem shortcut_digit_split (s x : Nat) :
    let p := 2 ^ s
    let a := 3 ^ oddSteps s x
    oddSteps s (x % p) = oddSteps s x ∧
    orbit shortcut s (x % p) = orbit shortcut s x % a ∧
    x / p = orbit shortcut s x / a := by
  dsimp only
  have split := Nat.div_add_mod x (2 ^ s)
  have odds := oddSteps_affine s (x / 2 ^ s) (x % 2 ^ s)
  have hit := orbit_shortcut_affine s (x / 2 ^ s) (x % 2 ^ s)
  rw [split] at odds hit
  rw [← odds] at hit
  have small := shortcut_block_lt (s := s) (v := 1) (m := x % 2 ^ s) (by
    rw [Nat.mul_one]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide)))
  rw [Nat.mul_one, ← odds] at small
  refine ⟨odds.symm, ?_, ?_⟩
  · rw [hit, Nat.mul_add_mod, Nat.mod_eq_of_lt small]
  · rw [hit, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt small,
      Nat.add_zero]

/-- A target divisible by three has no odd predecessor. -/
theorem multiple_three_ancestor {m n r : Nat} (tri : 3 ∣ n)
    (meet : orbit shortcut r m = n) : n ≤ m := by
  induction r generalizing n with
  | zero => exact Nat.le_of_eq meet.symm
  | succ r ih =>
    rw [shortcut_orbit_add r 1] at meet
    change shortcut (orbit shortcut r m) = n at meet
    have h : orbit shortcut r m = 2 * n := by
      rw [shortcut] at meet
      split at meet
      · rename_i mod
        have eq := Nat.mod_add_div (orbit shortcut r m) 2
        rw [mod, Nat.zero_add, meet] at eq
        exact eq.symm
      · have impossible : 2 * n = 3 * orbit shortcut r m + 1 := by omega
        obtain ⟨v, hv⟩ := tri
        omega
    have := ih (Nat.dvd_trans tri (Nat.dvd_mul_left _ _)) h
    omega

/-- A visit to the first image from below must traverse the even parent. -/
theorem arrival_parent {n m l : Nat} (odd : n % 2 = 1) (tri : 3 ∣ n) (lt : m < n)
    (meet : orbit shortcut l m = shortcut n) :
    ∃ r, l = r + 1 ∧ orbit shortcut r m = 3 * n + 1 := by
  cases l with
  | zero =>
    change m = shortcut n at meet
    simp [shortcut, odd] at meet
    omega
  | succ r =>
    refine ⟨r, rfl, ?_⟩
    rw [shortcut_orbit_add r 1] at meet
    change shortcut (orbit shortcut r m) = shortcut n at meet
    by_cases same : orbit shortcut r m = n
    · have := multiple_three_ancestor tri same
      omega
    simp only [shortcut, odd, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at meet
    split at meet <;> omega

/-- Choose a suffix with the requested number of odd decisions. -/
theorem oddSteps_suffix {r m b : Nat} (enough : b ≤ oddSteps r m) :
    ∃ j s, r = j + s ∧ oddSteps s (orbit shortcut j m) = b := by
  induction r generalizing m with
  | zero =>
    simp [oddSteps] at enough
    exact ⟨0, 0, rfl, enough.symm⟩
  | succ r ih =>
    by_cases equal : oddSteps (r + 1) m = b
    · exact ⟨0, r + 1, by omega, equal⟩
    have less : b ≤ oddSteps r (shortcut m) := by
      rw [oddSteps] at enough equal
      split at enough <;> split at equal <;> omega
    obtain ⟨j, s, hj, hs⟩ := ih less
    exact ⟨j + 1, s, by omega, hs⟩

/-- Reach the first shortcut image of an odd multiple of 3^v from a
smaller positive number in exactly l shortcuts. The starts may vary. -/
def FirstImageArrival (v l : Nat) : Prop :=
  ∃ n m : Nat, n % 2 = 1 ∧ 3 ^ v ∣ n ∧ 0 < m ∧ m < n ∧
    orbit shortcut l m = shortcut n

/-- A path to 1 and a strict growth inequality. Visits to 1 before s
are permitted. -/
def ArrivalClock (v l : Nat) : Prop :=
  ∃ s j u : Nat, l = j + s + 1 ∧
    oddSteps s u = v + 1 ∧ orbit shortcut s u = 1 ∧ 2 ^ (s + j) < 3 ^ (v + j)

theorem shortcut_growth (j m : Nat) :
    2 ^ j * (orbit shortcut j m + 1) ≤ 3 ^ j * (m + 1) := by
  have odds := Nat.pow_le_pow_right (show 0 < 3 by decide) (oddSteps_le j m)
  rw [Nat.mul_add (3 ^ j), Nat.mul_one]
  exact Nat.le_trans (shortcut_envelope j m).2
    (Nat.add_le_add_right (Nat.mul_le_mul_right m odds) _)

/-- Remove the last halving and cut the remaining path just before its
last v+1 odd steps. The low binary part of the cut state then lands at 1. -/
theorem arrival_cut {v l : Nat} (hv : 0 < v) (visit : FirstImageArrival v l) :
    ArrivalClock v l := by
  obtain ⟨n, m, odd, tri, _, lt, meet⟩ := visit
  have dvd3 : 3 ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show 1 ≤ v from hv)) tri
  obtain ⟨r, hl, parent⟩ := arrival_parent odd dvd3 lt meet
  have enough : v + 1 ≤ oddSteps r m := by
    have cost := meeting_odd_run_cost (k := 1) (by change 2 ∣ n + 1; omega)
      tri lt (show orbit shortcut 1 n = orbit shortcut l m from meet.symm)
    rw [hl, oddSteps_add, parent, oddSteps, oddSteps] at cost
    split at cost <;> omega
  obtain ⟨j, s, hr, hs⟩ := oddSteps_suffix enough
  rw [hr, shortcut_orbit_add] at parent
  let x := orbit shortcut j m
  change oddSteps s x = _ at hs
  change orbit shortcut s x = _ at parent
  obtain ⟨q, hq⟩ := tri
  rw [hq, ← Nat.mul_assoc, Nat.mul_comm 3, ← Nat.pow_succ] at parent
  obtain ⟨a, b, c⟩ := shortcut_digit_split s x
  rw [parent, hs, Nat.mul_add_mod] at b
  have large : 1 < 3 ^ (v + 1) := Nat.pow_lt_pow_right (a := 3) (m := 0)
    (by decide) (by omega)
  rw [Nat.mod_eq_of_lt large] at b
  rw [parent, hs, Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt large,
    Nat.add_zero] at c
  refine ⟨s, j, x % 2 ^ s, by omega, a.trans hs, b, ?_⟩
  have first : 2 ^ s * q < x + 1 := by
    rw [← c]
    exact Nat.lt_succ_of_le (Nat.mul_div_le x _)
  have bound := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_left first (Nat.pow_pos (show 0 < 2 by decide) : 0 < 2 ^ j))
    (Nat.le_trans (shortcut_growth j m) (Nat.mul_le_mul_left _ (show m + 1 ≤ n from lt)))
  rw [hq, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
    Nat.add_comm j s, Nat.add_comm j v] at bound
  exact Nat.lt_of_mul_lt_mul_right bound

private theorem solve_ternary (A D j : Nat) :
    ∃ t, 3 ^ j ∣ A + 2 ^ D * t := by
  obtain ⟨r, _, ⟨h, hh⟩, hr⟩ := odd_run_residue D j
  let B := A * (3 ^ j - 1)
  have AB : A + B = 3 ^ j * A := by
    rw [Nat.mul_comm (3 ^ j)]
    have h : 3 ^ j - 1 + 1 = 3 ^ j := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
    calc
      A + B = A * (3 ^ j - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      _ = _ := by rw [h]
  refine ⟨h * B, ?_⟩
  rw [← Nat.mul_assoc, ← hh, Nat.add_mul, Nat.one_mul, Nat.add_comm (r * B),
    ← Nat.add_assoc, AB]
  exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_trans hr (Nat.dvd_mul_right _ _))

/-- Force both an arbitrarily long odd run at n and the j-step odd
preimage of the cut state. Both conditions persist on one progression. -/
theorem arrival_residue (v s j u K : Nat) :
    ∃ q₀, ∀ t : Nat,
      let q := q₀ + 2 ^ K * 3 ^ j * t
      2 ^ K ∣ 3 ^ v * q + 1 ∧ 3 ^ j ∣ 2 ^ s * q + u + 1 := by
  obtain ⟨r, _, hr, ⟨a, ha⟩⟩ := odd_run_residue K v
  obtain ⟨b, hb⟩ := solve_ternary (2 ^ s * a + u + 1) (s + K) j
  refine ⟨a + 2 ^ K * b, fun t => ?_⟩
  dsimp only
  constructor
  · rw [Nat.add_assoc, Nat.mul_add, Nat.add_right_comm, ← ha]
    apply Nat.dvd_add hr
    apply Nat.dvd_trans _ (Nat.dvd_mul_left _ _)
    apply Nat.dvd_add (Nat.dvd_mul_right _ _)
    exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  · rw [Nat.mul_add, Nat.mul_add]
    have base : 2 ^ s * a + 2 ^ s * (2 ^ K * b) + u + 1 =
        2 ^ s * a + u + 1 + 2 ^ (s + K) * b := by
      rw [Nat.pow_add]
      ac_rfl
    rw [Nat.add_right_comm _ (2 ^ s * (2 ^ K * 3 ^ j * t)), Nat.add_right_comm,
      base]
    apply Nat.dvd_add hb
    exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left _ _) (Nat.dvd_mul_right _ _))
      (Nat.dvd_mul_left _ _)

/-- Prepending only odd steps attains the largest possible growth.
The strict comparison is exactly what is needed to pay for the offset. -/
theorem arrival_prefix {v s j u q : Nat}
    (div : 3 ^ j ∣ 2 ^ s * q + u + 1)
    (big : 2 ^ j * (u + 1) < q) (large : 3 ^ j < q)
    (cost : 2 ^ (s + j) < 3 ^ (v + j)) :
    ∃ m, 0 < m ∧ m < 3 ^ v * q ∧ orbit shortcut j m = 2 ^ s * q + u := by
  obtain ⟨z, hz⟩ := div
  have high : 1 < z := by
    have ge := Nat.le_mul_of_pos_left q (Nat.pow_pos (by decide) : 0 < 2 ^ s)
    have : 3 ^ j * 1 < 3 ^ j * z := by rw [Nat.mul_one, ← hz]; omega
    exact Nat.lt_of_mul_lt_mul_left this
  have hm := Nat.le_mul_of_pos_left z (Nat.pow_pos (by decide) : 0 < 2 ^ j)
  let m := 2 ^ j * z - 1
  have eq : m + 1 = 2 ^ j * z := by dsimp [m]; omega
  have scale : 3 ^ j * (m + 1) = 2 ^ j * (2 ^ s * q + u + 1) := by
    rw [hz, eq, Nat.mul_left_comm]
  have less : m < 3 ^ v * q := by
    have gap := Nat.mul_le_mul_right q (show 2 ^ (s + j) + 1 ≤ 3 ^ (v + j) from cost)
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.pow_add, Nat.mul_comm (2 ^ s),
        Nat.mul_comm (3 ^ v), Nat.mul_assoc, Nat.mul_assoc] at gap
    have h : 3 ^ j * (m + 1) < 3 ^ j * (3 ^ v * q) := by
      rw [scale, Nat.add_assoc, Nat.mul_add]
      omega
    exact Nat.lt_of_le_of_lt (Nat.le_succ _) (Nat.lt_of_mul_lt_mul_left h)
  have first : orbit shortcut j m = 2 ^ s * q + u := by
    have h := shortcut_odd_run (show 2 ^ j ∣ m + 1 from ⟨z, eq⟩)
    rw [scale] at h
    have := Nat.mul_left_cancel (Nat.pow_pos (by decide)) h
    omega
  exact ⟨m, by omega, less, first⟩

/-- A prescribed return to 1 generates a visit to the first image. -/
theorem arrival_lift {v s j u q : Nat}
    (odd : (3 ^ v * q) % 2 = 1)
    (div : 3 ^ j ∣ 2 ^ s * q + u + 1)
    (big : 2 ^ j * (u + 1) < q) (large : 3 ^ j < q)
    (cost : 2 ^ (s + j) < 3 ^ (v + j))
    (count : oddSteps s u = v + 1) (one : orbit shortcut s u = 1) :
    ∃ m, 0 < m ∧ m < 3 ^ v * q ∧
      orbit shortcut (j + s + 1) m = shortcut (3 ^ v * q) := by
  obtain ⟨m, pos, less, first⟩ := arrival_prefix div big large cost
  refine ⟨m, pos, less, ?_⟩
  rw [shortcut_orbit_add (j+s) 1, shortcut_orbit_add j s, first,
    orbit_shortcut_affine, count, one, Nat.pow_succ, Nat.mul_comm (3 ^ v),
    Nat.mul_assoc]
  change shortcut (3 * (3 ^ v * q) + 1) = _
  rw [shortcut, shortcut]
  split <;> split <;> omega

/-- Each feasible clock works on a full infinite progression, with an
independently chosen minimum length K of the original odd run. -/
theorem arrival_progression {v l : Nat} (clock : ArrivalClock v l)
    {K : Nat} (hK : 0 < K) :
    ∃ base stride : Nat, 0 < stride ∧ ∀ t : Nat,
      let n := base + stride * t
      2 ^ K ∣ n + 1 ∧ 3 ^ v ∣ n ∧
        ∃ m : Nat, 0 < m ∧ m < n ∧ orbit shortcut l m = shortcut n := by
  obtain ⟨s, j, u, hl, count, one, cost⟩ := clock
  obtain ⟨a, ha⟩ := arrival_residue v s j u K
  let M := 2 ^ j * (u + 1) + 3 ^ j + 1
  let P := 2 ^ K * 3 ^ j
  have pos : 0 < P := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  refine ⟨3 ^ v * (a + P * M), 3 ^ v * P, Nat.mul_pos (Nat.pow_pos (by decide)) pos, ?_⟩
  intro t
  dsimp only
  rw [Nat.mul_assoc (3 ^ v) P t, ← Nat.mul_add, Nat.add_assoc a, ← Nat.mul_add P]
  let q := a + P * (M + t)
  obtain ⟨run, div⟩ := ha (M + t)
  have even : 2 ∣ 3 ^ v * q + 1 :=
    Nat.dvd_trans (Nat.pow_dvd_pow 2 (show 1 ≤ K from hK)) run
  have big : M ≤ q := by
    have := Nat.le_mul_of_pos_left (M + t) pos
    dsimp only [q]
    omega
  refine ⟨run, Nat.dvd_mul_right _ _, ?_⟩
  rw [hl]
  dsimp only [M] at big
  exact arrival_lift (q := q) (by omega) div (by omega) (by omega) cost count one

/-- Exact equivalence at each individual deadline, with no bound on the
start. The condition on the right only looks at paths ending at 1. -/
theorem firstImageArrival_iff {v l : Nat} (hv : 0 < v) :
    FirstImageArrival v l ↔ ArrivalClock v l := by
  refine ⟨arrival_cut hv, ?_⟩
  intro clock
  obtain ⟨base, stride, _, all⟩ := arrival_progression clock (K := 1) (by decide)
  obtain ⟨even, tri, m, pos, lt, hit⟩ := all 0
  change 2 ∣ base + stride * 0 + 1 at even
  exact ⟨_, m, by omega, tri, pos, lt, hit⟩

end ConjectureLab.Collatz
