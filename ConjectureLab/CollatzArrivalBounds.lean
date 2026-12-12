module

public import ConjectureLab.CollatzArrival

/-!
# Sharp examples and a general bound for first-image arrivals

Only paths to 1 enter the finite test. An odd count fixes a lower bound
on the multiplier, making the number of candidate auxiliary starts small.
-/

@[expose] public section
namespace ConjectureLab.Collatz

/-- An extra step can be spent at the beginning of the rising prefix.
The progression of original starts is allowed to change. -/
theorem ArrivalClock.succ {v l : Nat} (h : ArrivalClock v l) : ArrivalClock v (l + 1) := by
  obtain ⟨s, j, u, hl, occ, one, gain⟩ := h
  refine ⟨s, j+1, u, by omega, occ, one, ?_⟩
  rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ]
  omega

theorem ArrivalClock.mono {v l l' : Nat} (h : ArrivalClock v l) (le : l ≤ l') :
    ArrivalClock v l' := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem one_laps (b : Nat) :
    oddSteps (2 * b) 1 = b ∧ orbit shortcut (2 * b) 1 = 1 := by
  induction b with
  | zero => exact ⟨rfl, rfl⟩
  | succ b ih =>
    rw [Nat.mul_add, Nat.mul_one, oddSteps_add, shortcut_orbit_add, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- A simple uniform upper bound, attained at v = 1. -/
theorem arrivalClock_linear (v : Nat) : ArrivalClock v (3 * v + 7) := by
  obtain ⟨count, one⟩ := one_laps (v+1)
  refine ⟨2 * (v+1), v+4, 1, by omega, count, one, ?_⟩
  rw [show 2 * (v + 1) + (v + 4) = 3 * v + 6 by omega,
    show v + (v + 4) = 2 * v + 4 by omega, Nat.pow_add, Nat.pow_add,
    Nat.pow_mul, Nat.pow_mul]
  have le := Nat.pow_le_pow_left (show 8 ≤ 9 by decide) v
  have pos : 0 < 9 ^ v := Nat.pow_pos (by decide)
  change 8 ^ v * 64 < 9 ^ v * 81
  omega

theorem oddSteps_mono {s t : Nat} (le : s ≤ t) (u : Nat) :
    oddSteps s u ≤ oddSteps t u := by
  rw [← Nat.add_sub_of_le le, oddSteps_add]
  exact Nat.le_add_right _ _

/-- Clock exclusions can ignore an auxiliary start whose trajectory has
not entered the cycle by the time being tested. -/
theorem return_clock_floor_cycle {b t W : Nat}
    (width : 2 ^ t < 3 ^ b * W)
    (test : ∀ u : Fin W, oddSteps t u.val < b ∨ 2 < orbit shortcut t u.val)
    {s u : Nat} (count : oddSteps s u = b) (one : orbit shortcut s u = 1) :
    t < s := by
  by_cases le : s ≤ t
  · have h := (shortcut_envelope s u).1
    rw [one, Nat.mul_one, count] at h
    have pow := Nat.pow_le_pow_right (show 0 < 2 by decide) le
    have small : u < W := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt
      (Nat.le_trans h pow) width)
    have htest : oddSteps t u < b ∨ 2 < orbit shortcut t u := test ⟨u, small⟩
    rcases htest with low | high
    · have := oddSteps_mono le u
      omega
    · have stay (r : Nat) : orbit shortcut r 1 = 1 ∨ orbit shortcut r 1 = 2 := by
        induction r with
        | zero => exact Or.inl rfl
        | succ r ih =>
          rw [shortcut_orbit_add r 1]
          rcases ih with e | e
          · rw [e]; exact Or.inr rfl
          · rw [e]; exact Or.inl rfl
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le le
      rw [hr, shortcut_orbit_add, one] at high
      have := stay r
      omega
  · omega

/-- A finite test rules out *every* return with b odd decisions by
time t. For the width W it suffices that 3^b W exceeds 2^t. -/
theorem return_clock_floor {b t W : Nat}
    (width : 2 ^ t < 3 ^ b * W)
    (test : ∀ u : Fin W, oddSteps t u.val < b)
    {s u : Nat} (count : oddSteps s u = b) (one : orbit shortcut s u = 1) :
    t < s := by
  exact return_clock_floor_cycle width (fun u => Or.inl (test u)) count one

/-- A lower bound on the return clock gives a simultaneous exclusion for
all odd multiples of 3^v. -/
theorem no_early_arrival {v S L : Nat} (hv : 0 < v)
    (floor : ∀ s u : Nat, oddSteps s u = v + 1 → orbit shortcut s u = 1 → S ≤ s)
    (gap : 3 ^ (v + L) ≤ 2 ^ L * 3 ^ S)
    {l : Nat} (early : l ≤ L + 1) : ¬FirstImageArrival v l := by
  intro h
  obtain ⟨s, j, u, hl, count, one, gain⟩ := (arrival_cut hv h).mono early
  have hs := Nat.pow_le_pow_right (show 0 < 3 by decide) (floor s u count one)
  have hgap := Nat.le_trans gap (Nat.mul_le_mul_left (2 ^ L) hs)
  have time : L = s + j := by omega
  rw [time, show v + (s + j) = v + j + s by omega, Nat.pow_add 3 (v+j)] at hgap
  exact Nat.not_lt_of_ge hgap (Nat.mul_lt_mul_of_pos_right gain (Nat.pow_pos (by decide)))

/-- No start in the entire first ternary class admits a faster visit. -/
theorem firstImageArrival_one (l : Nat) :
    FirstImageArrival 1 l ↔ 10 ≤ l := by
  constructor
  · intro h
    by_cases early : l ≤ 9
    · have floor : ∀ s u : Nat, oddSteps s u = 1 + 1 → orbit shortcut s u = 1 → 4 ≤ s :=
        fun _ _ => return_clock_floor (t := 3) (W := 1) (by decide) (by decide)
      exact False.elim (no_early_arrival (L := 8) (by decide) floor (by decide) early h)
    · omega
  · exact fun le => (firstImageArrival_iff (by decide : 0 < 1)).2
      ((arrivalClock_linear 1).mono le)

set_option maxRecDepth 4096 in
/-- At v=40 the ordinary orbit of 27 supplies the optimal return clock.
The lower bound needs just seventeen tiny auxiliary residues. -/
theorem firstImageArrival_forty (l : Nat) :
    FirstImageArrival 40 l ↔ 83 ≤ l := by
  constructor
  · intro h
    by_cases early : l ≤ 82
    · have floor : ∀ s u : Nat, oddSteps s u = 40 + 1 → orbit shortcut s u = 1 → 70 ≤ s :=
        fun _ _ => return_clock_floor (t := 69) (W := 17) (by decide) (by decide)
      exact False.elim (no_early_arrival (L := 81) (by decide) floor (by decide) early h)
    · omega
  · intro le
    have clock : ArrivalClock 40 83 :=
      ⟨70, 12, 27, rfl, by decide, by decide, by decide⟩
    exact (firstImageArrival_iff (by decide : 0 < 40)).2 (clock.mono le)

end ConjectureLab.Collatz
