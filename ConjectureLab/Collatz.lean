module

public import Init

/-! # The classical Collatz conjecture

The open statement is a proposition. The theorems below relate both maps, verify the
example at 27, and certify affine residue classes through smaller-start witnesses.
-/

@[expose] public section
namespace ConjectureLab.Collatz

/-- One ordinary step, including the even value immediately after an odd step. -/
def step (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Combine an odd step with the one division by two that necessarily follows. -/
def shortcut (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The value after exactly `k` applications of `f`, counting the starting value as step zero. -/
def orbit (f : Nat → Nat) : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => orbit f k (f n)

def ReachesOne (f : Nat → Nat) (n : Nat) : Prop := ∃ k, orbit f k n = 1

/-- The open conjecture quantifies over all positive starting values. -/
def CollatzConjecture : Prop := ∀ n : Nat, 0 < n → ReachesOne step n

private theorem ordinary_of_shortcut (k n : Nat) (h : orbit shortcut k n = 1) :
    ReachesOne step n := by
  induction k generalizing n with
  | zero => exact ⟨0, h⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih (shortcut n) h
    by_cases he : n % 2 = 0
    · exact ⟨j + 1, by simpa [orbit, shortcut, step, he] using hj⟩
    · have he' : (3 * n + 1) % 2 = 0 := by omega
      exact ⟨j + 2, by simpa [orbit, shortcut, step, he, he'] using hj⟩

private theorem shortcut_of_ordinary (k n : Nat) (h : orbit step k n = 1) :
    ReachesOne shortcut n := by
  induction k generalizing n with
  | zero => exact ⟨0, h⟩
  | succ k ih =>
    obtain ⟨j, hj⟩ := ih (step n) h
    by_cases he : n % 2 = 0
    · exact ⟨j + 1, by simpa [orbit, shortcut, step, he] using hj⟩
    · have he' : (3 * n + 1) % 2 = 0 := by omega
      cases j with
      | zero =>
        simp [orbit, step, he] at hj
        omega
      | succ j =>
        exact ⟨j + 1, by simpa [orbit, shortcut, step, he, he'] using hj⟩

/-- Both maps reach 1 from exactly the same starting values. -/
theorem reachesOne_iff_shortcut (n : Nat) : ReachesOne step n ↔ ReachesOne shortcut n := by
  constructor
  · rintro ⟨k, hk⟩
    exact shortcut_of_ordinary k n hk
  · rintro ⟨k, hk⟩
    exact ordinary_of_shortcut k n hk

set_option maxRecDepth 4096 in
/-- 27 first reaches 1 at step 111. Its peak on this segment is 9232, reached at step 77. -/
theorem orbit_27 :
    orbit step 111 27 = 1 ∧
    (∀ k : Fin 111, orbit step k.val 27 ≠ 1) ∧
    orbit step 77 27 = 9232 ∧
    (∀ k : Fin 112, orbit step k.val 27 ≤ 9232) := by decide

/-- Count the odd steps in a shortcut prefix. -/
def oddSteps : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n => oddSteps k (shortcut n) + (if n % 2 = 0 then 0 else 1)

private theorem shortcut_add_twice (n p : Nat) :
    shortcut (n + 2 * p) = shortcut n + (if n % 2 = 0 then p else 3 * p) := by
  have hpar : (n + 2 * p) % 2 = n % 2 := by omega
  by_cases he : n % 2 = 0 <;> simp [shortcut, hpar, he] <;> omega

/-- Fixing the low bits makes a shortcut prefix affine in the remaining bits. -/
theorem orbit_shortcut_affine (k q r : Nat) :
    orbit shortcut k (2 ^ k * q + r) =
      3 ^ oddSteps k r * q + orbit shortcut k r := by
  induction k generalizing q r with
  | zero => simp [orbit, oddSteps]
  | succ k ih =>
    have offset : 2 ^ (k + 1) * q + r = r + 2 * (2 ^ k * q) := by
      rw [Nat.pow_succ]
      ac_rfl
    by_cases he : r % 2 = 0
    · have first : shortcut (2 ^ (k + 1) * q + r) = 2 ^ k * q + shortcut r := by
        rw [offset, shortcut_add_twice]
        simp [he, Nat.add_comm]
      simpa only [orbit, first, oddSteps, ite_eq_left he, Nat.add_zero] using
        ih q (shortcut r)
    · have first : shortcut (2 ^ (k + 1) * q + r) = 2 ^ k * (3 * q) + shortcut r := by
        rw [offset, shortcut_add_twice]
        simp [he, Nat.add_comm, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      simp only [orbit, first, oddSteps, ite_eq_right he]
      rw [ih (3 * q) (shortcut r), Nat.pow_succ]
      ac_rfl

/-- The affine inverse gives a valid preimage when the difference is nonnegative and divisible. -/
theorem orbit_shortcut_preimage (k s y : Nat)
    (le_target : orbit shortcut k s ≤ y)
    (divisible : (y - orbit shortcut k s) % (3 ^ oddSteps k s) = 0) :
    orbit shortcut k (2 ^ k * ((y - orbit shortcut k s) / (3 ^ oddSteps k s)) + s) = y := by
  have exact_division := Nat.mod_add_div (y - orbit shortcut k s) (3 ^ oddSteps k s)
  rw [divisible, Nat.zero_add] at exact_division
  rw [orbit_shortcut_affine, exact_division, Nat.sub_add_cancel le_target]

/-- These two conditions characterize the endpoint of a prefix on one residue class. -/
theorem orbit_shortcut_preimage_iff (k s y : Nat) :
    (∃ p : Nat, orbit shortcut k (2 ^ k * p + s) = y) ↔
      orbit shortcut k s ≤ y ∧
        (y - orbit shortcut k s) % (3 ^ oddSteps k s) = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    rw [orbit_shortcut_affine] at hp
    rw [← hp]
    constructor
    · omega
    · simp
  · rintro ⟨le_target, divisible⟩
    exact ⟨_, orbit_shortcut_preimage k s y le_target divisible⟩

/-- Equality of two shortcut prefixes is exactly equality of their affine endpoints. -/
theorem orbit_shortcut_meeting_iff (k l r s q p : Nat) :
    orbit shortcut k (2 ^ k * q + r) = orbit shortcut l (2 ^ l * p + s) ↔
      3 ^ oddSteps k r * q + orbit shortcut k r =
        3 ^ oddSteps l s * p + orbit shortcut l s := by
  simp only [orbit_shortcut_affine]

private theorem linear_meetings_iff (n m dn dm y z dy dz : Nat) :
    (∀ t : Nat, 0 < m + dm * t ∧ m + dm * t < n + dn * t ∧ y + dy * t = z + dz * t) ↔
      0 < m ∧ m < n ∧ dm ≤ dn ∧ y = z ∧ dy = dz := by
  constructor
  · intro h
    have at_zero := h 0
    simp only [Nat.mul_zero, Nat.add_zero] at at_zero
    obtain ⟨positive, smaller, same⟩ := at_zero
    have at_one := (h 1).2.2
    simp only [Nat.mul_one] at at_one
    have stride : dm ≤ dn := by
      by_cases ordered : dm ≤ dn
      · exact ordered
      · have gain := Nat.mul_le_mul_right (n + 1) (show dn + 1 ≤ dm by omega)
        rw [Nat.add_mul, Nat.one_mul] at gain
        have smaller_at := (h (n + 1)).2.1
        omega
    exact ⟨positive, smaller, stride, same, by omega⟩
  · rintro ⟨positive, smaller, stride, same, gain⟩ t
    have grows := Nat.mul_le_mul_right t stride
    exact ⟨by omega, by omega, by rw [same, gain]⟩

/-- The base and stride conditions exactly characterize uniform certificates on a progression. -/
theorem orbit_shortcut_meeting_progression_iff (k l r s q p dq dp : Nat) :
    (∀ t : Nat,
      0 < 2 ^ l * (p + dp * t) + s ∧
      2 ^ l * (p + dp * t) + s < 2 ^ k * (q + dq * t) + r ∧
      orbit shortcut k (2 ^ k * (q + dq * t) + r) =
        orbit shortcut l (2 ^ l * (p + dp * t) + s)) ↔
      0 < 2 ^ l * p + s ∧
      2 ^ l * p + s < 2 ^ k * q + r ∧
      2 ^ l * dp ≤ 2 ^ k * dq ∧
      3 ^ oddSteps k r * q + orbit shortcut k r =
        3 ^ oddSteps l s * p + orbit shortcut l s ∧
      3 ^ oddSteps k r * dq = 3 ^ oddSteps l s * dp := by
  simp only [orbit_shortcut_affine]
  simpa only [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm] using
      linear_meetings_iff (2 ^ k * q + r) (2 ^ l * p + s) (2 ^ k * dq) (2 ^ l * dp)
        (3 ^ oddSteps k r * q + orbit shortcut k r)
        (3 ^ oddSteps l s * p + orbit shortcut l s)
        (3 ^ oddSteps k r * dq) (3 ^ oddSteps l s * dp)

/-- Dividing the opposite coefficient by the gcd makes the two endpoint strides agree. -/
theorem meeting_gcd_strides (a c : Nat) :
    a * (c / Nat.gcd a c) = c * (a / Nat.gcd a c) := by
  let g := Nat.gcd a c
  have ha : a / g * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a c)
  have hc : c / g * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right a c)
  calc
    a * (c / g) = (a / g * g) * (c / g) := congrArg (fun x => x * (c / g)) ha.symm
    _ = (c / g * g) * (a / g) := by ac_rfl
    _ = c * (a / g) := congrArg (fun x => x * (a / g)) hc

private theorem orbit_add_steps (f : Nat → Nat) (k l n : Nat) :
    orbit f (k + l) n = orbit f l (orbit f k n) := by
  induction k generalizing n with
  | zero => simp [orbit]
  | succ k ih =>
    rw [show (k + 1) + l = (k + l) + 1 by omega]
    simpa only [orbit] using ih (f n)

/-- Once two shortcut trajectories meet, advancing both by the same count preserves the meeting. -/
theorem shortcut_meeting_advance {n m k l : Nat}
    (meeting : orbit shortcut k n = orbit shortcut l m) (extra : Nat) :
    orbit shortcut (k + extra) n = orbit shortcut (l + extra) m := by
  rw [orbit_add_steps shortcut k extra n, orbit_add_steps shortcut l extra m, meeting]

/-- Multiplying a start by a power of two prepends that many shortcut divisions. -/
theorem orbit_shortcut_prepend_twos (extra k n : Nat) :
    orbit shortcut (extra + k) (2 ^ extra * n) = orbit shortcut k n := by
  have zero_orbit (j : Nat) : orbit shortcut j 0 = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => simpa only [orbit, show shortcut 0 = 0 from rfl] using ih
  have zero_odds (j : Nat) : oddSteps j 0 = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [oddSteps, shortcut, ih]
  have divided : orbit shortcut extra (2 ^ extra * n) = n := by
    simpa only [Nat.add_zero, zero_orbit, zero_odds, Nat.pow_zero, Nat.one_mul] using
      orbit_shortcut_affine extra n 0
  rw [orbit_add_steps, divided]

private theorem shortcut_cycle (k : Nat) :
    orbit shortcut k 1 = 1 ∨ orbit shortcut k 1 = 2 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [orbit_add_steps shortcut k 1 1]
    rcases ih with h | h
    · rw [h]
      exact Or.inr rfl
    · rw [h]
      exact Or.inl rfl

private theorem reachesOne_after_shortcut (n l : Nat) (h : ReachesOne shortcut n) :
    ReachesOne shortcut (orbit shortcut l n) := by
  obtain ⟨j, reaches⟩ := h
  by_cases before : j ≤ l
  · have shift := orbit_add_steps shortcut j (l - j) n
    rw [show j + (l - j) = l by omega, reaches] at shift
    rw [shift]
    rcases shortcut_cycle (l - j) with h₁ | h₂
    · rw [h₁]
      exact ⟨0, rfl⟩
    · rw [h₂]
      exact ⟨1, rfl⟩
  · refine ⟨j - l, ?_⟩
    rw [← orbit_add_steps, show l + (j - l) = j by omega, reaches]

/-- Convergence of one start transfers to any shortcut orbit it meets. -/
theorem reachesOne_of_shortcut_meeting {n m k l : Nat}
    (meeting : orbit shortcut k n = orbit shortcut l m)
    (h : ReachesOne step m) : ReachesOne step n := by
  apply (reachesOne_iff_shortcut n).2
  obtain ⟨j, reaches⟩ := reachesOne_after_shortcut m l ((reachesOne_iff_shortcut m).1 h)
  refine ⟨k + j, ?_⟩
  rw [orbit_add_steps, meeting, reaches]

/-- A smaller-start witness for every positive start above 1 would prove the conjecture. -/
theorem collatz_of_smaller_meetings
    (witness : ∀ n : Nat, 1 < n → ∃ m k l : Nat,
      0 < m ∧ m < n ∧ orbit shortcut k n = orbit shortcut l m) : CollatzConjecture := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro positive
    by_cases one : n = 1
    · subst n
      exact ⟨0, rfl⟩
    · obtain ⟨m, k, l, hm, smaller, meeting⟩ := witness n (by omega)
      exact reachesOne_of_shortcut_meeting meeting (ih m smaller hm)

private theorem eval_class (k r a b q : Nat)
    (multiplier : 3 ^ oddSteps k r = a) (offset : orbit shortcut k r = b) :
    orbit shortcut k (2 ^ k * q + r) = a * q + b := by
  rw [orbit_shortcut_affine, multiplier, offset]

/-- The first residue-class certificate uses prefixes of lengths 15 and 5. -/
theorem merge_11247 (q : Nat) :
    0 < 23328 * q + 8007 ∧
    23328 * q + 8007 < 32768 * q + 11247 ∧
    orbit shortcut 15 (32768 * q + 11247) = 59049 * q + 20270 ∧
    orbit shortcut 5 (23328 * q + 8007) = 59049 * q + 20270 := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact eval_class 15 11247 59049 20270 q (by decide) (by decide)
  · have address : 23328 * q + 8007 = 2 ^ 5 * (729 * q + 250) + 7 := by
      change 23328 * q + 8007 = 32 * (729 * q + 250) + 7
      omega
    rw [address, eval_class 5 7 81 20 (729 * q + 250) (by decide) (by decide)] <;> omega

/-- The second residue-class certificate uses prefixes of lengths 16 and 6. -/
theorem merge_20383 (q : Nat) :
    0 < 46656 * q + 14511 ∧
    46656 * q + 14511 < 65536 * q + 20383 ∧
    orbit shortcut 16 (65536 * q + 20383) = 177147 * q + 55100 ∧
    orbit shortcut 6 (46656 * q + 14511) = 177147 * q + 55100 := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact eval_class 16 20383 177147 55100 q (by decide) (by decide)
  · have address : 46656 * q + 14511 = 2 ^ 6 * (729 * q + 226) + 47 := by
      change 46656 * q + 14511 = 64 * (729 * q + 226) + 47
      omega
    rw [address, eval_class 6 47 243 182 (729 * q + 226) (by decide) (by decide)] <;> omega

/-- The third residue-class certificate uses prefixes of lengths 17 and 7. -/
theorem merge_3999 (q : Nat) :
    0 < 93312 * q + 2847 ∧
    93312 * q + 2847 < 131072 * q + 3999 ∧
    orbit shortcut 17 (131072 * q + 3999) = 531441 * q + 16220 ∧
    orbit shortcut 7 (93312 * q + 2847) = 531441 * q + 16220 := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact eval_class 17 3999 531441 16220 q (by decide) (by decide)
  · have address : 93312 * q + 2847 = 2 ^ 7 * (729 * q + 22) + 31 := by
      change 93312 * q + 2847 = 128 * (729 * q + 22) + 31
      omega
    rw [address, eval_class 7 31 729 182 (729 * q + 22) (by decide) (by decide)] <;> omega

/-- A residue-class certificate with eighteen forward steps and five witness steps. -/
theorem merge_1127 (q : Nat) :
    0 < 209952 * q + 903 ∧
    209952 * q + 903 < 262144 * q + 1127 ∧
    orbit shortcut 18 (262144 * q + 1127) = 531441 * q + 2288 ∧
    orbit shortcut 5 (209952 * q + 903) = 531441 * q + 2288 := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact eval_class 18 1127 531441 2288 q (by decide) (by decide)
  · have address : 209952 * q + 903 = 2 ^ 5 * (6561 * q + 28) + 7 := by
      change 209952 * q + 903 = 32 * (6561 * q + 28) + 7
      omega
    rw [address, eval_class 5 7 81 20 (6561 * q + 28) (by decide) (by decide)] <;> omega

/-- A residue-class certificate with nineteen forward steps and six witness steps. -/
theorem merge_52639 (q : Nat) :
    0 < 419904 * q + 42159 ∧
    419904 * q + 42159 < 524288 * q + 52639 ∧
    orbit shortcut 19 (524288 * q + 52639) = 1594323 * q + 160076 ∧
    orbit shortcut 6 (419904 * q + 42159) = 1594323 * q + 160076 := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact eval_class 19 52639 1594323 160076 q (by decide) (by decide)
  · have address : 419904 * q + 42159 = 2 ^ 6 * (6561 * q + 658) + 47 := by
      change 419904 * q + 42159 = 64 * (6561 * q + 658) + 47
      omega
    rw [address, eval_class 6 47 243 182 (6561 * q + 658) (by decide) (by decide)] <;> omega

/-- A residue-class certificate with twenty forward steps and four witness steps. -/
theorem merge_5055 (q : Nat) :
    0 < 944784 * q + 4555 ∧
    944784 * q + 4555 < 1048576 * q + 5055 ∧
    orbit shortcut 20 (1048576 * q + 5055) = 1594323 * q + 7688 ∧
    orbit shortcut 4 (944784 * q + 4555) = 1594323 * q + 7688 := by
  refine ⟨by omega, by omega, ?_, ?_⟩
  · exact eval_class 20 5055 1594323 7688 q (by decide) (by decide)
  · have address : 944784 * q + 4555 = 2 ^ 4 * (59049 * q + 284) + 11 := by
      change 944784 * q + 4555 = 16 * (59049 * q + 284) + 11
      omega
    rw [address, eval_class 4 11 27 20 (59049 * q + 284) (by decide) (by decide)] <;> omega

end ConjectureLab.Collatz
