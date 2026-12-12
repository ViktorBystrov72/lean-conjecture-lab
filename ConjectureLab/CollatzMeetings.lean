module

public import ConjectureLab.Collatz

/-!
# How long can two shortcut trajectories stay apart?

A start congruent to -1 modulo 2^k has the largest possible affine offset at
time k. Comparing *two* paths to that endpoint also constrains the low ternary
digits of the start. This gives an obstruction to all bounded-depth
smaller-start certificates, including certificates with unequal path lengths.
-/

@[expose] public section
namespace ConjectureLab.Collatz

theorem shortcut_orbit_add (a b n : Nat) :
    orbit shortcut (a + b) n = orbit shortcut b (orbit shortcut a n) := by
  induction a generalizing n with
  | zero => simp [orbit]
  | succ a ih =>
    rw [show (a + 1) + b = (a + b) + 1 by omega]
    exact ih (shortcut n)

theorem oddSteps_add (a b n : Nat) :
    oddSteps (a + b) n = oddSteps a n + oddSteps b (orbit shortcut a n) := by
  induction a generalizing n with
  | zero => simp [oddSteps, orbit]
  | succ a ih =>
    rw [show (a + 1) + b = (a + b) + 1 by omega]
    simp only [oddSteps, orbit, ih]
    omega

theorem oddSteps_le (k n : Nat) : oddSteps k n ≤ k := by
  induction k generalizing n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := ih (shortcut n)
    rw [oddSteps]
    split <;> omega

/-- Bounds for the affine intercept, with all denominators cleared. -/
theorem shortcut_envelope (k n : Nat) :
    3 ^ oddSteps k n * n ≤ 2 ^ k * orbit shortcut k n ∧
    2 ^ k * (orbit shortcut k n + 1) ≤ 3 ^ oddSteps k n * n + 3 ^ k := by
  induction k generalizing n with
  | zero => simp [orbit, oddSteps]
  | succ k ih =>
    let a := 3 ^ oddSteps k (shortcut n)
    have ha : a ≤ 3 ^ k :=
      Nat.pow_le_pow_right (by decide) (oddSteps_le k (shortcut n))
    obtain ⟨lower, upper⟩ := ih (shortcut n)
    change a * shortcut n ≤ _ at lower
    change _ ≤ a * shortcut n + _ at upper
    rw [orbit, oddSteps, Nat.pow_succ 2, Nat.pow_succ 3,
      Nat.mul_right_comm (2 ^ k) 2, Nat.mul_right_comm (2 ^ k) 2]
    by_cases even : n % 2 = 0
    · have h : a * shortcut n * 2 = a * n := by
        rw [Nat.mul_assoc, show shortcut n * 2 = n by simp [shortcut, even] <;> omega]
      simp only [even, ↓reduceIte, Nat.add_zero]
      dsimp only [a] at *
      constructor <;> omega
    · have h : a * shortcut n * 2 = a * 3 * n + a := by
        rw [Nat.mul_assoc, show shortcut n * 2 = 3 * n + 1 by simp [shortcut, even] <;> omega,
          Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      have ineq : a * 3 * n ≤ a * shortcut n * 2 := by
        rw [h]
        exact Nat.le_add_right _ _
      simp only [even, ↓reduceIte, Nat.pow_succ]
      dsimp only [a] at *
      constructor <;> omega

/-- The upper envelope is attained by the entire class -1 modulo 2^k. -/
theorem shortcut_odd_run {k n : Nat} (run : 2 ^ k ∣ n + 1) :
    2 ^ k * (orbit shortcut k n + 1) = 3 ^ k * (n + 1) := by
  induction k generalizing n with
  | zero => simp [orbit]
  | succ k ih =>
    obtain ⟨v, hv⟩ := run
    rw [Nat.pow_succ] at hv
    have h : n + 1 = 2 ^ k * v * 2 := by rw [hv, Nat.mul_right_comm]
    have next : (shortcut n + 1) * 2 = 3 * (n + 1) := by
      simp [shortcut, show n % 2 ≠ 0 by omega]
      omega
    have div : 2 ^ k ∣ shortcut n + 1 := by
      refine ⟨v * 3, ?_⟩
      rw [← Nat.mul_assoc]
      omega
    rw [orbit, Nat.pow_succ, Nat.mul_right_comm, ih div, Nat.mul_assoc, next, Nat.pow_succ,
      Nat.mul_assoc]

/-- A whole dyadic block maps below a strict endpoint determined by the
actual odd count. This also applies to blocks other than the first one. -/
theorem shortcut_block_lt {s m v : Nat} (below : m < 2 ^ s * v) :
    orbit shortcut s m < 3 ^ oddSteps s m * v := by
  induction s generalizing m v with
  | zero => simpa [orbit, oddSteps] using below
  | succ s ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm] at below
    rw [orbit, oddSteps]
    by_cases even : m % 2 = 0
    · simp only [even, ↓reduceIte, Nat.add_zero]
      apply ih
      simp [shortcut, even]
      omega
    · simp only [even, ↓reduceIte, Nat.pow_succ, Nat.mul_assoc]
      apply ih
      rw [Nat.mul_left_comm]
      simp [shortcut, even]
      omega

/-- At equal times even the slope-weighted starts must be ordered. -/
theorem meeting_odd_run_lower {k n x : Nat} (run : 2 ^ k ∣ n + 1)
    (meet : orbit shortcut k n = orbit shortcut k x) :
    3 ^ k * n ≤ 3 ^ oddSteps k x * x := by
  have eq := shortcut_odd_run run
  rw [meet, Nat.mul_add (3 ^ k), Nat.mul_one] at eq
  have := (shortcut_envelope k x).2
  omega

theorem meeting_odd_run_order {k n x : Nat} (run : 2 ^ k ∣ n + 1)
    (meet : orbit shortcut k n = orbit shortcut k x) : n ≤ x := by
  have h := Nat.pow_le_pow_right (show 0 < 3 by decide) (oddSteps_le k x)
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (meeting_odd_run_lower run meet) (Nat.mul_le_mul_right x h))
    (Nat.pow_pos (by decide))

/-- A shorter witness path cannot catch an all-odd run. -/
theorem meeting_odd_run_longer {k l m n : Nat} (run : 2 ^ k ∣ n + 1) (lt : m < n)
    (meet : orbit shortcut k n = orbit shortcut l m) : k < l := by
  by_cases h : l ≤ k
  · have bound := (shortcut_envelope l m).2
    have h3 := Nat.pow_le_pow_right (show 0 < 3 by decide) (oddSteps_le l m)
    have grow : 2 ^ l * (orbit shortcut k n + 1) ≤ 3 ^ l * (m + 1) := by
      rw [meet, Nat.mul_add, Nat.mul_one]
      exact Nat.le_trans bound (Nat.add_le_add_right (Nat.mul_le_mul_right m h3) _)
    have extra := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) (k - l)
    have scale := Nat.mul_le_mul extra grow
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add,
      Nat.sub_add_cancel h, shortcut_odd_run run] at scale
    have := Nat.le_of_mul_le_mul_left scale (Nat.pow_pos (by decide))
    omega
  · omega

/-- If the other path has s extra steps, its starting block and the
original start satisfy a two-sided inequality. -/
theorem meeting_odd_run_bounds {k s m n : Nat} (run : 2 ^ k ∣ n + 1)
    (meet : orbit shortcut k n = orbit shortcut (s + k) m) :
    3 ^ k * n < 3 ^ oddSteps (s + k) m * (m / 2 ^ s + 1) ∧
    3 ^ oddSteps (s + k) m * m < 2 ^ s * (3 ^ k * (n + 1)) := by
  constructor
  · rw [shortcut_orbit_add] at meet
    have anch := meeting_odd_run_lower run meet
    have block : m < 2 ^ s * (m / 2 ^ s + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      have := Nat.mod_add_div m (2 ^ s)
      have := Nat.mod_lt m (Nat.pow_pos (show 0 < 2 by decide) : 0 < 2 ^ s)
      omega
    rw [oddSteps_add, Nat.add_comm (oddSteps s m), Nat.pow_add, Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt anch (Nat.mul_lt_mul_of_pos_left
      (shortcut_block_lt block) (Nat.pow_pos (by decide)))
  · have lower := (shortcut_envelope (s + k) m).1
    rw [← meet, Nat.pow_add, Nat.mul_assoc] at lower
    rw [← shortcut_odd_run run]
    exact Nat.lt_of_le_of_lt lower (Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.pow_pos (by decide)))
      (Nat.pow_pos (by decide)))

private theorem interval_not_multiple {a p b n m : Nat}
    (ha : 0 < a) (hp : 0 < p) (lt : m < n) (rem : ¬p ∣ m)
    (lo : b * n < a * (m / p + 1)) (hi : a * m < p * (b * (n + 1))) :
    ¬a ∣ b * n := by
  rintro ⟨v, hv⟩
  rw [hv] at lo
  have : v < m / p + 1 := Nat.lt_of_mul_lt_mul_left lo
  have hvle := (Nat.le_div_iff_mul_le hp).mp (show v ≤ m / p by omega)
  rw [Nat.mul_comm v] at hvle
  have hlt : p * v < m := Nat.lt_of_le_of_ne hvle (fun h => rem ⟨v, h.symm⟩)
  have base : p * b * n = a * (p * v) := by
    rw [Nat.mul_assoc, hv, Nat.mul_left_comm]
  have ratio : p * b < a := by
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    rw [base]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_trans hlt lt) ha
  rw [← Nat.mul_assoc, Nat.mul_add, Nat.mul_one, base] at hi
  have gap := Nat.mul_le_mul_left a (show p * v + 1 ≤ m from hlt)
  rw [Nat.mul_add, Nat.mul_one] at gap
  omega

/-- A smaller witness must use enough odd steps to go beyond the ternary
divisibility already forced at the target. No bound on m or s is assumed. -/
theorem meeting_odd_run_not_dvd {k s m n : Nat} (run : 2 ^ k ∣ n + 1) (lt : m < n)
    (meet : orbit shortcut k n = orbit shortcut (s + k) m) :
    ¬3 ^ oddSteps (s + k) m ∣ 3 ^ k * n := by
  have hp : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have rem : ¬2 ^ s ∣ m := by
    rintro ⟨v, hv⟩
    rw [hv, orbit_shortcut_prepend_twos] at meet
    have := meeting_odd_run_order run meet
    have := Nat.le_mul_of_pos_left v hp
    omega
  obtain ⟨lo, hi⟩ := meeting_odd_run_bounds run meet
  exact interval_not_multiple (Nat.pow_pos (by decide)) hp lt rem lo hi

/-- The k original odd steps and all v factors of 3 in n have to be
exceeded by the *odd* count in the competing path. -/
theorem meeting_odd_run_cost {k l m n v : Nat}
    (run : 2 ^ k ∣ n + 1) (tri : 3 ^ v ∣ n) (lt : m < n)
    (meet : orbit shortcut k n = orbit shortcut l m) :
    k + v < oddSteps l m := by
  have longer := meeting_odd_run_longer run lt meet
  obtain ⟨s, rfl⟩ : ∃ s, l = s + k := ⟨l - k, by omega⟩
  by_cases le : oddSteps (s + k) m ≤ k + v
  · exfalso
    apply meeting_odd_run_not_dvd run lt meet
    apply Nat.dvd_trans (Nat.pow_dvd_pow 3 le)
    rw [Nat.pow_add]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) tri
  · omega

/-- With d additional odd steps the two starts must belong to corresponding
ternary and binary blocks, even if the smaller start is unknown. -/
theorem meeting_odd_run_blocks {k s m n d : Nat} (run : 2 ^ k ∣ n + 1)
    (meet : orbit shortcut k n = orbit shortcut (s + k) m)
    (odds : oddSteps (s + k) m = k + d) :
    n / 3 ^ d = m / 2 ^ s := by
  obtain ⟨lo, hi⟩ := meeting_odd_run_bounds run meet
  rw [odds, Nat.pow_add, Nat.mul_assoc] at lo
  rw [odds, Nat.pow_add, Nat.mul_assoc, Nat.mul_left_comm (2 ^ s)] at hi
  have lt := Nat.lt_of_mul_lt_mul_left lo
  have gt := Nat.lt_of_mul_lt_mul_left hi
  have p : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have q : 0 < 3 ^ d := Nat.pow_pos (by decide)
  have first : n / 3 ^ d < m / 2 ^ s + 1 := by
    rw [Nat.div_lt_iff_lt_mul q, Nat.mul_comm]
    exact lt
  have second : m / 2 ^ s ≤ n / 3 ^ d := by
    rw [Nat.le_div_iff_mul_le q]
    have h := Nat.mul_le_mul_left (3 ^ d) (Nat.mul_div_le m (2 ^ s))
    rw [Nat.mul_left_comm] at h
    have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt h gt)
    rw [Nat.mul_comm]
    omega
  omega

/-- Construct one simultaneous residue in a full period by lifting a single
binary digit at a time. -/
theorem odd_run_residue (k v : Nat) :
    ∃ r, r < 2 ^ k * 3 ^ v ∧ 2 ^ k ∣ r + 1 ∧ 3 ^ v ∣ r := by
  induction k with
  | zero =>
    exact ⟨0, Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
      by simp, Nat.dvd_zero _⟩
  | succ k ih =>
    obtain ⟨r, below, ⟨x, hx⟩, div⟩ := ih
    have odd : 3 ^ v % 2 = 1 := by
      rw [Nat.pow_mod]
      simp
    rw [Nat.pow_succ, Nat.mul_right_comm]
    by_cases even : x % 2 = 0
    · refine ⟨r, by omega, ⟨x / 2, ?_⟩, div⟩
      rw [hx, Nat.mul_assoc, show 2 * (x / 2) = x by omega]
    · refine ⟨r + 2 ^ k * 3 ^ v, by omega, ⟨(x + 3 ^ v) / 2, ?_⟩,
        Nat.dvd_add div (Nat.dvd_mul_left _ _)⟩
      rw [Nat.add_right_comm, hx, ← Nat.mul_add, Nat.mul_assoc,
        show 2 * ((x + 3 ^ v) / 2) = x + 3 ^ v by omega]

/-- No fixed bounds on the two prefix lengths suffice. For each pair of
bounds one whole infinite progression escapes every such certificate. -/
theorem unbounded_meeting_depth (K L : Nat) :
    ∃ r, r < 2 ^ K * 3 ^ L ∧ ∀ t : Nat,
      let n := r + 2 ^ K * 3 ^ L * (t + 2)
      1 < n ∧ ∀ m k l : Nat, m < n → k ≤ K → l ≤ L →
        orbit shortcut k n ≠ orbit shortcut l m := by
  obtain ⟨r, below, run, tri⟩ := odd_run_residue K L
  refine ⟨r, below, fun t => ?_⟩
  have pos : 0 < 2 ^ K * 3 ^ L :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have := Nat.le_mul_of_pos_left (t + 2) pos
  refine ⟨by omega, ?_⟩
  intro m k l smaller hk hl meet
  have even : 2 ^ K ∣ r + 2 ^ K * 3 ^ L * (t + 2) + 1 := by
    rw [Nat.add_right_comm, Nat.mul_assoc]
    exact Nat.dvd_add run (Nat.dvd_mul_right _ _)
  have three : 3 ^ L ∣ r + 2 ^ K * 3 ^ L * (t + 2) := by
    rw [Nat.mul_comm (2 ^ K), Nat.mul_assoc]
    exact Nat.dvd_add tri (Nat.dvd_mul_right _ _)
  have cost := meeting_odd_run_cost (Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) even)
    three smaller meet
  have := oddSteps_le l m
  omega

end ConjectureLab.Collatz
