module

public import ConjectureLab.CollatzArrival

/-!
# Lower bounds for competitors in ternary unit classes

For an odd run starting at n = a modulo 3^v, a fast meeting would
project to the orbit of some u ≤ a. Two small positive choices of a
avoid such a projected meeting. They cover both residues modulo nine
allowed for a periodic least counterexample.
-/

@[expose] public section
namespace ConjectureLab.Collatz.UnitRuns

variable {a v n m k s h d q u x : Nat}

/-- A finite set of small trajectories can obstruct meetings on an
entire residue class. The time and the scale are unrestricted. -/
def Clear (a : Nat) : Prop :=
  0 < a ∧ ∀ u ≤ a, ∀ s h, 3^h*a ≤ orbit shortcut s u →
    orbit shortcut s u < 3^h*(a+1) → h = 0 ∧ u = a

private theorem interval (run : 2^k ∣ n+1)
    (hit : orbit shortcut k n = orbit shortcut k x) (c : oddSteps k x + h = k) :
    3^h*n ≤ x ∧ x < 3^h*(n+1) := by
  have low := meeting_odd_run_lower run hit
  have high := shortcut_odd_run run
  rw [hit] at high
  have r : 3^oddSteps k x*x < 3^k*(n+1) := by
    rw [← high]
    exact Nat.lt_of_le_of_lt (shortcut_envelope k x).1
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.two_pow_pos _))
  have w : 3^k = 3^oddSteps k x*3^h := by rw [← Nat.pow_add,c]
  rw [w,Nat.mul_assoc] at low r
  exact ⟨Nat.le_of_mul_le_mul_left low (Nat.pow_pos (by decide)),Nat.lt_of_mul_lt_mul_left r⟩

private theorem projected (clear : Clear a)
    (lt : 2^s*q+u < 3^d*q+a) (count : oddSteps s u = d+h)
    (lo : 3^h*a ≤ orbit shortcut s u) (hi : orbit shortcut s u < 3^h*(a+1)) :
    False := by
  have grow : a ≤ u → 2^s < 3^d := by
    intro ha
    apply Nat.lt_of_mul_lt_mul_right (a:=q)
    omega
  have b := (shortcut_envelope s u).1
  rw [count,Nat.pow_add,Nat.mul_assoc] at b
  have small : u ≤ a := by
    by_cases bigger : u ≤ a
    · exact bigger
    exfalso
    have e := Nat.mul_lt_mul_of_pos_right (grow (by omega))
      (Nat.mul_pos (Nat.pow_pos (by decide) : 0 < 3^h) (Nat.succ_pos a))
    have t := Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos s)) e
    have l := Nat.mul_le_mul_left (3^d) (Nat.mul_le_mul_left (3^h)
      (show a+1 ≤ u by omega))
    exact (Nat.not_lt_of_ge (Nat.le_trans l b)) t
  obtain ⟨rfl,rfl⟩ := clear.2 u small s h lo hi
  simp only [Nat.pow_zero,Nat.one_mul] at b hi
  exact Nat.not_lt_of_ge (Nat.le_trans b (Nat.mul_le_mul_left _ (by omega)))
    (Nat.mul_lt_mul_of_pos_right (grow (Nat.le_refl u)) clear.1)

/-- A meeting projects to the small class representative even when
a is larger than 3^d. No bound on the high part q is needed. -/
theorem cost (clear : Clear a) (run : 2^k ∣ n+1) (tri : 3^v ∣ n-a) (pa : a ≤ n)
    (lt : m < n) (hit : orbit shortcut k n = orbit shortcut s m) :
    k + v < oddSteps s m := by
  have longer := meeting_odd_run_longer run lt hit
  have more := meeting_odd_run_cost (v:=0) run (by simp) lt hit
  obtain ⟨L,rfl⟩ : ∃ L, s = L+k := ⟨s-k,by omega⟩
  obtain ⟨d,c⟩ : ∃ d, oddSteps (L+k) m = k+d := ⟨oddSteps (L+k) m-k,by omega⟩
  by_cases far : v < d
  · omega
  obtain ⟨q,hq⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show d ≤ v by omega)) tri
  have form : n = 3^d*q+a := by omega
  have base : q ≤ n / 3^d := by
    apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
    rw [Nat.mul_comm]
    omega
  rw [meeting_odd_run_blocks run hit c] at base
  have pre := (Nat.le_div_iff_mul_le (Nat.two_pow_pos L)).mp base
  rw [Nat.mul_comm] at pre
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le pre
  rw [shortcut_orbit_add] at hit
  obtain ⟨h,ch⟩ := Nat.exists_eq_add_of_le (oddSteps_le k (orbit shortcut L m))
  obtain ⟨lo,hi⟩ := interval run hit ch.symm
  rw [oddSteps_add] at c
  have w : oddSteps L u = d+h := by
    have l : oddSteps L m = d+h := by omega
    rwa [hu,oddSteps_affine] at l
  rw [hu,orbit_shortcut_affine,w,Nat.pow_add,Nat.mul_comm (3^d) (3^h),
    Nat.mul_assoc,form,Nat.mul_add] at lo
  rw [hu,orbit_shortcut_affine,w,Nat.pow_add,Nat.mul_comm (3^d) (3^h),
    Nat.mul_assoc,form,Nat.add_assoc,Nat.mul_add] at hi
  exact (projected (q:=q) clear (by omega) w (by omega) (by omega)).elim

theorem one : Clear 1 := by
  refine ⟨by decide,?_⟩
  intro u p s h lo hi
  have b : orbit shortcut s u ≤ 2 ∧ (u=0 → orbit shortcut s u = 0) := by
    clear lo hi
    induction s with
    | zero => simp only [orbit]; omega
    | succ s ih =>
      rw [shortcut_orbit_add s 1]
      simp only [orbit,shortcut]
      split <;> omega
  have pos : 0 < 3^h := Nat.pow_pos (by decide)
  have q : h = 0 := by
    cases h with
    | zero => rfl
    | succ h =>
      rw [Nat.pow_succ] at lo
      have : 0 < 3^h := Nat.pow_pos (by decide)
      omega
  exact ⟨q,by omega⟩

private def small (x : Nat) : Prop :=
  x ≤ 5 ∨ x = 8 ∨ x = 10 ∨ x = 11 ∨ x = 13 ∨ x = 17 ∨ x = 20 ∨ x = 26

private theorem after (p : u ≤ 7) (s : Nat) : small (orbit shortcut (s+1) u) := by
  induction s with
  | zero =>
    simp only [small,orbit,shortcut]
    split <;> omega
  | succ s ih =>
    rw [shortcut_orbit_add (s+1) 1]
    change small (shortcut (orbit shortcut (s+1) u))
    unfold small at ih ⊢
    generalize orbit shortcut (s+1) u = z at ih ⊢
    unfold shortcut
    split <;> omega

theorem seven : Clear 7 := by
  refine ⟨by decide,?_⟩
  intro u p s h lo hi
  have b : s = 0 ∧ orbit shortcut s u = u ∨ small (orbit shortcut s u) := by
    cases s with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ s => exact Or.inr (after p s)
  unfold small at b
  cases h with
  | zero => rw [Nat.pow_zero] at lo hi; omega
  | succ h =>
    cases h with
    | zero => change 3*7 ≤ _ at lo; change _ < 3*(7+1) at hi; omega
    | succ h =>
      have : 9 ≤ 3^(h+1+1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ h+1+1)
      omega

end ConjectureLab.Collatz.UnitRuns
