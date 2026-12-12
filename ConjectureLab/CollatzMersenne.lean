module

public import ConjectureLab.CollatzArrivalBounds

/-!
# First-image arrivals in Mersenne families

The possible deadlines are the same even if the original start is restricted
to arbitrarily large Mersenne numbers. The exponents form a progression,
obtained by lifting powers of four through the successive powers of three.
-/

@[expose] public section
namespace ConjectureLab.Collatz

private theorem four_power_lift (h : Nat) :
    ∃ z : Nat, 4 ^ (3 ^ h) = 1 + 3 ^ (h + 1) * (1 + 3 * z) := by
  induction h with
  | zero => exact ⟨0, rfl⟩
  | succ h ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + 3 ^ h * (1 + 3 * z) ^ 2 + (3 ^ h) ^ 2 * (1 + 3 * z) ^ 3, ?_⟩
    rw [Nat.pow_succ 3 h, Nat.pow_mul, hz, Nat.pow_succ 3 (h+1), Nat.pow_succ 3 h]
    grind

private theorem four_mod_three (E : Nat) : 4 ^ E % 3 = 1 := by
  rw [Nat.pow_mod]
  simp

private theorem four_power_shift {h E A t : Nat} (base : 4 ^ E = A + 3 ^ (h+1) * t)
    (w : Nat) :
    ∃ b : Nat, 4 ^ (E + 3 ^ h * w) = A + 3 ^ (h+1) * b ∧ b % 3 = (t+w) % 3 := by
  induction w with
  | zero => exact ⟨t, by simpa using base, rfl⟩
  | succ w ih =>
    obtain ⟨b, hb, rem⟩ := ih
    obtain ⟨z, hz⟩ := four_power_lift h
    refine ⟨b + 4 ^ (E + 3 ^ h * w) * (1 + 3 * z), ?_, ?_⟩
    · rw [Nat.mul_succ, ← Nat.add_assoc, Nat.pow_add 4 _ (3 ^ h), hz, Nat.mul_add,
        Nat.mul_one, Nat.mul_add (3 ^ (h + 1)) b, ← Nat.add_assoc, ← hb,
        Nat.mul_left_comm (3 ^ (h + 1))]
    · rw [Nat.add_mod, Nat.mul_mod, four_mod_three, Nat.add_mul_mod_self_left,
        rem, ← Nat.add_assoc, Nat.add_mod (t+w)]


/-- Every number congruent to one modulo three can be matched modulo
any power of three, and the match persists for a full exponent class.
The nonnegative quotient ensures that the power is at least the target. -/
theorem four_power_progression (h r : Nat) :
    ∃ E : Nat, 0 < E ∧ ∀ w : Nat, ∃ t : Nat,
      4 ^ (E + 3 ^ h * w) = 1 + 3 * r + 3 ^ (h+1) * t := by
  suffices ∃ E t : Nat, 0 < E ∧ 4 ^ E = 1 + 3 * r + 3 ^ (h+1) * t by
    obtain ⟨E, t, pos, he⟩ := this
    refine ⟨E, pos, fun w => ?_⟩
    obtain ⟨b, hb, _⟩ := four_power_shift he w
    exact ⟨b, hb⟩
  induction h with
  | zero =>
    let E := 1 + 3 * r
    have high : E < 4 ^ E := Nat.lt_pow_self (by decide)
    have rem := four_mod_three E
    refine ⟨E, 4 ^ E / 3 - r, by dsimp [E]; omega, ?_⟩
    change 4 ^ E = 1 + 3 * r + 3 * (4 ^ E / 3 - r)
    dsimp only [E] at *
    omega
  | succ h ih =>
    obtain ⟨E, t, pos, he⟩ := ih
    obtain ⟨b, hb, rem⟩ := four_power_shift he (2 * t)
    have div : 3 ∣ b := by omega
    obtain ⟨a, ha⟩ := div
    refine ⟨E + 3 ^ h * (2 * t), a, by omega, ?_⟩
    rw [hb, ha, Nat.pow_succ 3 (h+1), Nat.mul_assoc]


/-- Match the required low ternary digits of a Mersenne number
with a uniform lower bound on its cofactor. -/
theorem mersenne_residue {v : Nat} (hv : 0 < v) (s j u B : Nat) :
    ∃ N : Nat, B < N ∧ ∀ w : Nat, ∃ q : Nat,
      2 ^ (N + 2 * 3 ^ (v+j-1) * w) = 1 + 3 ^ v * q ∧
      3 ^ j ∣ 2 ^ s * q + u + 1 ∧ 2 ^ j * (u + 1) < q ∧ 3 ^ j < q := by
  obtain ⟨a, ha⟩ := arrival_residue v s j u 0
  simp only [Nat.pow_zero, Nat.one_mul] at ha
  let M := 2 ^ j * (u + 1) + 3 ^ j + 1
  let A := a + 3 ^ j * M
  let h := v + j - 1
  obtain ⟨E, pos, all⟩ := four_power_progression h (3 ^ (v-1) * A)
  have va : 3 * (3 ^ (v-1) * A) = 3 ^ v * A := by
    rw [← Nat.mul_assoc, Nat.mul_comm 3, ← Nat.pow_succ, show (v-1).succ = v by omega]
  have hvj : 3 ^ (h + 1) = 3 ^ v * 3 ^ j := by
    rw [← Nat.pow_add, show h + 1 = v + j by dsimp [h]; omega]
  have ge := Nat.le_mul_of_pos_left B (Nat.pow_pos (by decide) : 0 < 3 ^ h)
  refine ⟨2 * (E + 3 ^ h * B), by omega, fun w => ?_⟩
  let J := E + 3 ^ h * (B + w)
  obtain ⟨t, ht⟩ := all (B + w)
  let q := a + 3 ^ j * (M + t)
  have eq : 2 ^ (2 * J) = 1 + 3 ^ v * q := by
    rw [Nat.pow_mul]
    change 4 ^ J = _
    rw [ht, va, hvj, Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add]
    dsimp only [A, q]
    rw [Nat.mul_add (3 ^ j) M t, Nat.add_assoc a]
  obtain ⟨_, div⟩ := ha (M + t)
  have big : M ≤ q := by
    have := Nat.le_mul_of_pos_left (M + t) (Nat.pow_pos (by decide) : 0 < 3 ^ j)
    dsimp only [q]
    omega
  have p : 2 * (E + 3 ^ h * B) + 2 * 3 ^ (v + j - 1) * w = 2 * J := by
    dsimp only [J, h]
    rw [Nat.mul_add (3 ^ _), ← Nat.add_assoc, Nat.mul_add 2 (E + _), Nat.mul_assoc]
  rw [p]
  dsimp only [M] at big
  exact ⟨q, eq, div, by omega, by omega⟩

/-- Preserve one specific return clock on an arithmetic progression of
even exponents. The period in the exponent is twice 3^(v+j-1). -/
theorem mersenne_clock_lift {v s j u : Nat} (hv : 0 < v)
    (count : oddSteps s u = v + 1) (one : orbit shortcut s u = 1)
    (cost : 2 ^ (s + j) < 3 ^ (v + j)) (B : Nat) :
    ∃ N : Nat, B < N ∧ ∀ w : Nat,
      let n := 2 ^ (N + 2 * 3 ^ (v+j-1) * w) - 1
      3 ^ v ∣ n ∧ ∃ m, 0 < m ∧ m < n ∧
        orbit shortcut (j + s + 1) m = shortcut n := by
  obtain ⟨N, hn, all⟩ := mersenne_residue hv s j u B
  refine ⟨N, hn, fun w => ?_⟩
  obtain ⟨q, eq, div, big, large⟩ := all w
  have even : 2 ∣ 2 ^ (N + 2 * 3 ^ (v+j-1) * w) := Nat.pow_dvd_pow 2 (by omega : 1 ≤ _)
  dsimp only
  rw [eq, Nat.add_comm 1, Nat.add_sub_cancel]
  exact ⟨Nat.dvd_mul_right _ _, arrival_lift (q := q) (by omega) div big large cost count one⟩

/-- A full progression of Mersenne exponents, past any prescribed bound. -/
def MersenneArrival (v l : Nat) : Prop :=
  ∀ B : Nat, ∃ N P : Nat, B < N ∧ 0 < P ∧ ∀ w : Nat,
    let n := 2 ^ (N + P * w) - 1
    3 ^ v ∣ n ∧ ∃ m, 0 < m ∧ m < n ∧ orbit shortcut l m = shortcut n

/-- The optimal deadline is unchanged by the Mersenne restriction. -/
theorem mersenneArrival_iff {v l : Nat} (hv : 0 < v) :
    MersenneArrival v l ↔ FirstImageArrival v l := by
  constructor
  · intro h
    obtain ⟨N, P, pos, _, all⟩ := h 0
    obtain ⟨dvd, m, hm, lt, hit⟩ := all 0
    refine ⟨_, m, ?_, dvd, hm, lt, hit⟩
    have even : 2 ∣ 2 ^ (N + P * 0) := Nat.pow_dvd_pow 2 (show 1 ≤ N + P * 0 by omega)
    have big : 0 < 2 ^ (N + P * 0) := Nat.pow_pos (by decide)
    omega
  · intro h B
    obtain ⟨s, j, u, hl, count, one, cost⟩ := arrival_cut hv h
    obtain ⟨N, large, all⟩ := mersenne_clock_lift hv count one cost B
    rw [hl]
    exact ⟨N, _, large, Nat.mul_pos (by decide) (Nat.pow_pos (by decide)), all⟩

theorem mersenneArrival_one (l : Nat) : MersenneArrival 1 l ↔ 10 ≤ l :=
  (mersenneArrival_iff (by decide)).trans (firstImageArrival_one l)

theorem mersenneArrival_forty (l : Nat) : MersenneArrival 40 l ↔ 83 ≤ l :=
  (mersenneArrival_iff (by decide)).trans (firstImageArrival_forty l)


/-- An explicit progression realizing the optimal ten-step deadline.
At t = 0 the two original starts are 1048575 and 736447. -/
theorem mersenne_twenty (t : Nat) :
    let n := 2 ^ (20 + 486*t) - 1
    3 ∣ n ∧ ∃ m : Nat, 0 < m ∧ m < n ∧ orbit shortcut 10 m = shortcut n := by
  obtain ⟨b, hb, _⟩ := four_power_shift (h := 5) (E := 10) (A := 1048576) (t := 0)
    (by decide) t
  let q := 349525 + 243*b
  have eq : 2 ^ (20 + 486*t) = 1 + 3 ^ 1 * q := by
    rw [show 20 + 486*t = 2 * (10 + 3 ^ 5*t) by omega, Nat.pow_mul]
    change 4 ^ (10 + 3 ^ 5*t) = _
    rw [hb]
    dsimp only [q]
    omega
  have even : 2 ∣ 2 ^ (20 + 486*t) := Nat.pow_dvd_pow 2 (by omega : 1 ≤ _)
  dsimp only
  rw [eq, Nat.add_comm 1, Nat.add_sub_cancel]
  have div : 3 ^ 5 ∣ 2 ^ 4 * q + 1 + 1 := by dsimp only [q]; omega
  exact ⟨Nat.dvd_mul_right 3 q, arrival_lift (v := 1) (q := q) (by omega)
    div (by dsimp only [q]; omega) (by dsimp only [q]; omega) (by decide)
    (by decide) (by decide)⟩

end ConjectureLab.Collatz
