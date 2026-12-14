module

public import ConjectureLab.CollatzQueryTest
public import Mathlib.Data.Nat.Dist

/-!
# An integer distance for paths with different odd counts
-/

@[expose] public section
namespace ConjectureLab.Collatz.Coalescence

open Partners

variable {a b x y t d : ℕ}

/-- Scale the path with fewer odd inputs to the odd count of its partner. -/
def gap (a b x y : ℕ) := Nat.dist (3^(b-a)*x) (3^(a-b)*y)

theorem gap_comm (a b x y : ℕ) : gap a b x y = gap b a y x := Nat.dist_comm _ _

theorem gap_of_le (l : a ≤ b) (x y : ℕ) :
    gap a b x y = Nat.dist (3^(b-a)*x) y := by
  simp [gap,Nat.sub_eq_zero_of_le l]

theorem gap_self (a x y : ℕ) : gap a a x y = Nat.dist x y := by simp [gap]

theorem gap_zero_le (l : a ≤ b) (u : 0 < b → ¬3 ∣ y)
    (z : gap a b x y = 0) : a=b ∧ x=y := by
  rw [gap_of_le l] at z
  have eq := Nat.eq_of_dist_eq_zero z
  rcases l.eq_or_lt with rfl|h
  · exact ⟨rfl,by simpa using eq⟩
  exact (u (by omega) (eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : b-a ≠ 0)) x)).elim

theorem gap_zero (u : 0 < a → ¬3 ∣ x) (v : 0 < b → ¬3 ∣ y) :
    gap a b x y = 0 ↔ x=y ∧ a=b := by
  constructor
  · intro z
    rcases le_total a b with l|l
    · exact (gap_zero_le l v z).symm
    rw [gap_comm] at z
    obtain ⟨rfl,rfl⟩ := gap_zero_le l u z
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  rw [gap_self,Nat.dist_self]

def separation (t x y : ℕ) :=
  gap (oddSteps t x) (oddSteps t y) (orbit shortcut t x) (orbit shortcut t y)

theorem zero_iff : separation t x y = 0 ↔ Meet t x y :=
  gap_zero (fun h => unit_target h) (fun h => unit_target h)

theorem separated (h : ¬Meet t x y) : 0 < separation t x y :=
  Nat.pos_of_ne_zero (fun z => h (zero_iff.mp z))

theorem double_distance (a b x y : ℕ) :
    gap a b (2*x) (2*y) = 2*gap a b x y := by
  unfold gap
  rw [mul_left_comm _ 2 x,mul_left_comm _ 2 y,Nat.dist_mul_left]

/-- Advancing the path with at least as many odd steps costs at most four. -/
theorem leading (l : a ≤ b) (h : 0 < gap a b x y) :
    gap a (b+1) x (3*y+1) ≤ 4*gap a b x y := by
  rw [gap_of_le l] at h
  rw [gap_of_le (by omega : a ≤ b+1),gap_of_le l,show b+1-a=b-a+1 by omega,
    pow_succ',mul_assoc]
  unfold Nat.dist at *
  omega

/-- Advancing the other path uses the current imbalance in odd counts. -/
theorem trailing (l : a < b) (r : b ≤ d) (h : 0 < gap a b x y) :
    gap (a+1) b (3*x+1) y ≤ (1+3^(d-(a+1)))*gap a b x y := by
  have u : 3^(b-(a+1)) ≤ 3^(d-(a+1))*gap a b x y :=
    (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.sub_le_sub_right r _)).trans
      (Nat.le_mul_of_pos_right _ h)
  rw [gap_of_le l.le] at u
  have aux (a b c r : ℕ) (g : c ≤ r*Nat.dist a b) :
      Nat.dist (a+c) b ≤ Nat.dist a b + r*Nat.dist a b := by
    unfold Nat.dist at *
    omega
  rw [gap_of_le l,gap_of_le l.le,add_mul,one_mul,mul_add,mul_one,← mul_assoc,
    ← pow_succ,show b-(a+1)+1=b-a by omega]
  exact aux _ _ _ _ u

end ConjectureLab.Collatz.Coalescence
