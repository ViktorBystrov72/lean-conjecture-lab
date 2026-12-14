module

public import ConjectureLab.CollatzQueryPhase

/-!
# Uniform binomial bounds on inverse paths at a fixed odd count

The shifts grow linearly in the odd count. Neither the height of
the target nor the number of bits of the source occurs in the shift.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Census

variable {y k d : ℕ}

/-- The index is one less than the positive odd count. -/
def scaled (k d y : ℕ) := 2*3^d * size k (d+1) y

def Bounds (d : ℕ) : Prop :=
  ∀ k y, ¬3 ∣ y →
    (k-(3*d+1)).choose (d+1) ≤ scaled k d y ∧
    scaled k d y ≤ (k+(3*d+1)).choose (d+1)

theorem base : Bounds 0 := by
  intro k y u
  simpa [scaled] using one u k

theorem shifted (ind : Bounds d) (k : ℕ) (u : ¬3 ∣ y) :
    (k+phase y-(3*d+4)).choose (d+2) ≤ scaled k (d+1) y ∧
    scaled k (d+1) y ≤ (k+phase y+(3*d+1)).choose (d+2) := by
  induction k generalizing y with
  | zero =>
    have := phase_le y
    rw [show 0 + phase y - (3*d+4) = 0 by omega,Nat.choose_zero_succ,
      scaled,zero_time (d+1),mul_zero]
    exact ⟨le_rfl,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨l,r⟩ := ih (show ¬3 ∣ 2*y by omega)
    rcases branches u k d with ⟨p,h⟩ | ⟨p,m,h⟩
    · have e : scaled (k+1) (d+1) y = scaled k (d+1) (2*y) := by
        unfold scaled
        rw [h]
      rw [e,show k+1+phase y = k+phase (2*y) by omega]
      exact ⟨l,r⟩
    have e : scaled (k+1) (d+1) y =
        scaled k (d+1) (2*y) + 3*scaled k d (parent y) := by
      unfold scaled
      rw [h,pow_succ']
      ring
    rw [e]
    obtain ⟨a,b⟩ := ind k (parent y) m
    have w := phase_le y
    constructor
    · exact (pascal_lower (by omega) (by omega) (d+1)).trans
        (Nat.add_le_add l (Nat.mul_le_mul_left 3 a))
    rw [show k+1+phase y+(3*d+1) = k+phase (2*y)+(3*d+1)+3 by omega]
    exact (Nat.add_le_add r (Nat.mul_le_mul_left 3 b)).trans
      (pascal_upper (by omega) (d+1))

theorem all_bounds (d : ℕ) : Bounds d := by
  induction d with
  | zero => exact base
  | succ d ih =>
    intro k y u
    have w := phase_le y
    obtain ⟨l,r⟩ := shifted ih k u
    exact ⟨(Nat.choose_le_choose _ (by omega)).trans l,r.trans (Nat.choose_le_choose _ (by omega))⟩

theorem binomial (p : 0 < d) (u : ¬3 ∣ y) (k : ℕ) :
    (k-(3*d-2)).choose d ≤ 2*3^(d-1)*size k d y ∧
    2*3^(d-1)*size k d y ≤ (k+(3*d-2)).choose d := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [Nat.succ_eq_add_one d,Nat.add_sub_cancel,show 3*(d+1)-2=3*d+1 by omega]
  exact all_bounds d k y u

/-- For first visits, the last two shortcut positions are prescribed.
The middle expression counts the possible starts times the unit period. -/
theorem to_four (d k : ℕ) :
    (k-(3*d+3)).choose (d+2) ≤ 2*3^(d+1)*size k (d+2) 4 ∧
    2*3^(d+1)*size k (d+2) 4 ≤ (k+(3*d+2)).choose (d+2) := by
  have a := shifted (all_bounds d) k (by decide : ¬3 ∣ 4)
  rwa [show phase 4 = 1 by rfl,show k+1-(3*d+4)=k-(3*d+3) by omega,
    show k+1+(3*d+1)=k+(3*d+2) by omega,scaled] at a

end Census
end ConjectureLab.Collatz
