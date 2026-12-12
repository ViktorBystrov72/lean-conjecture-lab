module

public import ConjectureLab.CollatzRunArrival

/-!
# Sharp time differences independent of odd-run length

The comparison (T^p(u) + 1) / 3^(oddSteps p u) is nonincreasing.
Testing it at just one time for each small u can exclude rivals on every
odd-run length, without generating any of the possible terminal words.
-/

@[expose] public section
namespace ConjectureLab.Collatz

theorem shortcut_count_growth (k x : Nat) :
    orbit shortcut k x + 1 ≤ 3 ^ oddSteps k x * (x + 1) := by
  induction k generalizing x with
  | zero => simp [orbit, oddSteps]
  | succ k ih =>
    rw [orbit, oddSteps, Nat.pow_add, Nat.mul_assoc]
    apply Nat.le_trans (ih (shortcut x))
    apply Nat.mul_le_mul_left
    rw [shortcut]
    split <;> simp only [Nat.pow_zero, Nat.pow_one, Nat.one_mul] <;> omega

/-- This one-time test applies to every prefix length k and every tail,
including tails longer than the auxiliary calculation itself. -/
theorem run_clock_floor {v t W : Nat}
    (width : 2 ^ t ≤ 3 ^ v * W)
    (test : ∀ u : Fin W,
      3 ^ oddSteps t u.val ≤ 3 ^ v * (orbit shortcut t u.val + 1))
    {p u h R : Nat} (count : oddSteps p u = v + h)
    (land : orbit shortcut p u = R) (gap : R + 1 < 3 ^ h) :
    t < p := by
  by_cases le : p ≤ t
  · have small : 3 ^ v * u < 2 ^ p := by
      have lower := (shortcut_envelope p u).1
      rw [land, count, Nat.add_comm v, Nat.pow_add, Nat.mul_assoc] at lower
      have high := Nat.lt_of_le_of_lt lower (Nat.mul_lt_mul_of_pos_left
        (show R < 3 ^ h by omega) (Nat.pow_pos (by decide)))
      rw [Nat.mul_comm (2 ^ p)] at high
      exact Nat.lt_of_mul_lt_mul_left high
    have lt : u < W := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le small
      (Nat.le_trans (Nat.pow_le_pow_right (by decide) le) width))
    have htest : 3 ^ oddSteps t u ≤ 3 ^ v * (orbit shortcut t u + 1) := test ⟨u, lt⟩
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le le
    rw [hr, oddSteps_add, shortcut_orbit_add, count, land, Nat.add_assoc, Nat.pow_add,
      Nat.add_comm h, Nat.pow_add] at htest
    have upper := Nat.le_of_mul_le_mul_left htest (Nat.pow_pos (by decide))
    have lower := Nat.lt_of_le_of_lt (shortcut_count_growth r R)
      (Nat.mul_lt_mul_of_pos_left gap (Nat.pow_pos (by decide)))
    exact False.elim (Nat.not_lt_of_ge upper lower)
  · omega

/-- Exclude every possible competitor with at most L extra steps. -/
theorem no_early_run_arrival {v t W L : Nat} (hv : 0 < v)
    (width : 2 ^ t ≤ 3 ^ v * W)
    (test : ∀ u : Fin W,
      3 ^ oddSteps t u.val ≤ 3 ^ v * (orbit shortcut t u.val + 1))
    (gap : 3 ^ (v + L) ≤ 2 ^ L * 3 ^ (t + 1))
    {l k : Nat} (early : l ≤ L) : ¬RunArrival v k l := by
  intro hit
  obtain ⟨p, j, u, h, R, time, _, count, land, edge, _, gain⟩ :=
    (run_clock_cut hv hit).mono early
  have floor := run_clock_floor width test count land edge
  have upper := Nat.le_trans gap (Nat.mul_le_mul_left (2 ^ L)
    (Nat.pow_le_pow_right (by decide) (show t + 1 ≤ p from floor)))
  rw [show v + L = v + j + p by omega, Nat.pow_add 3 (v+j)] at upper
  exact Nat.not_lt_of_ge upper (Nat.mul_lt_mul_of_pos_right gain (Nat.pow_pos (by decide)))


set_option maxRecDepth 4096 in
/-- At the first position the minimum time difference is 79. -/
theorem runArrival_thirtySix_first (L : Nat) : RunArrival 36 1 L ↔ 79 ≤ L := by
  rw [runArrival_first]
  constructor
  · intro hit
    by_cases early : L ≤ 78
    · have floor : ∀ s u : Nat, oddSteps s u = 36 + 1 → orbit shortcut s u = 1 → 65 ≤ s :=
        fun _ _ => return_clock_floor_cycle (t := 64) (W := 41) (by decide) (by decide)
      exact False.elim (no_early_arrival (L := 78) (by decide) floor (by decide)
        (by omega) hit)
    · omega
  · intro late
    have clock : ArrivalClock 36 80 := ⟨65, 14, 71, rfl, by decide, by decide, by decide⟩
    exact (firstImageArrival_iff (by decide)).mpr (clock.mono (by omega))

set_option maxRecDepth 4096 in
/-- Moving the target just one step farther saves five extra steps.
No later position improves the difference again, even in arbitrarily
long runs. The optimal auxiliary path goes from 31 to 5. -/
theorem runArrival_thirtySix {k : Nat} (hk : 2 ≤ k) (L : Nat) :
    RunArrival 36 k L ↔ 74 ≤ L := by
  constructor
  · intro hit
    by_cases early : L ≤ 73
    · exact False.elim (no_early_run_arrival (v := 36) (t := 62) (W := 31)
        (by decide) (by decide) (by decide) (by decide) early hit)
    · omega
  · intro late
    have clock : RunClock 36 2 74 :=
      ⟨63, 11, 31, 2, 5, rfl, by decide, by decide, by decide, by decide,
        by unfold RunTail; decide, by decide⟩
    exact ((runArrival_iff (by decide)).mpr clock).mono (by decide) hk late

set_option maxRecDepth 4096 in
/-- At v = 40 the optimal difference of 82 holds at every position. -/
theorem runArrival_forty {k : Nat} (hk : 1 ≤ k) (L : Nat) :
    RunArrival 40 k L ↔ 82 ≤ L := by
  constructor
  · intro hit
    by_cases early : L ≤ 81
    · exact False.elim (no_early_run_arrival (v := 40) (t := 69) (W := 49)
        (by decide) (by decide) (by decide) (by decide) early hit)
    · omega
  · intro late
    have hit : RunArrival 40 1 82 :=
      (runArrival_first _ _).mpr ((firstImageArrival_forty _).mpr (by decide))
    exact hit.mono (by decide) hk late

end ConjectureLab.Collatz
