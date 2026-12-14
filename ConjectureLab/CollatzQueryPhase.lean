module

public import ConjectureLab.CollatzQueryFibre

/-!
# A bounded discrepancy on the six unit residues modulo nine

With at least two odd steps left, the odd parent can contribute only
at 2 and 8 modulo 9. At either residue a single odd branch accounts
for three applications of Pascal's identity.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Census

variable {a b k d n y : ℕ}

theorem one (u : ¬3 ∣ y) (k : ℕ) :
    k-1 ≤ 2*size k 1 y ∧ 2*size k 1 y ≤ k+1 := by
  induction k using Nat.strong_induction_on generalizing y with
  | ind k ih =>
    match k with
    | 0 => rw [zero_time 0]; decide
    | 1 =>
      rw [expand 0 0,zero_time 0,zero_odd]
      split <;> decide
    | k+2 =>
      have h := ih k (by omega) (show ¬3 ∣ 2*(2*y) by omega)
      rw [expand (k+1) 0,expand k 0,zero_odd,zero_odd,show 0+1 = (1:ℕ) by rfl]
      split_ifs <;> omega

def phase (y : ℕ) : ℕ :=
  match y % 9 with
  | 2 => 3
  | 1 | 8 => 2
  | 4 | 5 => 1
  | _ => 0

theorem phase_le (y : ℕ) : phase y ≤ 3 := by unfold phase; split <;> decide

theorem phase_rule (u : ¬3 ∣ y) :
    (phase (2*y) = phase y + 1 ∧ (y%3 ≠ 2 ∨ 3 ∣ parent y)) ∨
    (phase y = phase (2*y) + 2 ∧ y%3 = 2 ∧ ¬3 ∣ parent y) := by
  unfold phase parent
  have eq : (2*y)%9 = (2*(y%9))%9 := by omega
  rw [eq]
  have cases : y%9=1 ∨ y%9=2 ∨ y%9=4 ∨ y%9=5 ∨ y%9=7 ∨ y%9=8 := by omega
  rcases cases with h|h|h|h|h|h <;> rw [h] <;> norm_num <;> omega

theorem branches (u : ¬3 ∣ y) (k d : ℕ) :
    (phase (2*y) = phase y+1 ∧ size (k+1) (d+2) y = size k (d+2) (2*y)) ∨
    (phase y = phase (2*y)+2 ∧ ¬3 ∣ parent y ∧
      size (k+1) (d+2) y = size k (d+2) (2*y) + size k (d+1) (parent y)) := by
  rw [expand]
  rcases phase_rule u with ⟨l,h|h⟩|⟨l,h,p⟩
  · exact .inl ⟨l,by rw [ite_eq_right h,add_zero]⟩
  · exact .inl ⟨l,by rw [multiple h]; simp⟩
  exact .inr ⟨l,p,by rw [ite_eq_left h]⟩

theorem pascal_upper (h : b ≤ a) (d : ℕ) :
    a.choose (d+1) + 3*b.choose d ≤ (a+3).choose (d+1) := by
  have r := Nat.choose_le_choose d h
  have s := Nat.choose_le_choose d (show b ≤ a+1 by omega)
  have t := Nat.choose_le_choose d (show b ≤ a+2 by omega)
  rw [Nat.choose_succ_succ' (a+2) d,Nat.choose_succ_succ' (a+1) d,
    Nat.choose_succ_succ' a d]
  omega

theorem peel (h : n ≤ b+1) (d : ℕ) :
    n.choose (d+1) ≤ (n-1).choose (d+1) + b.choose d := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.choose_succ_succ' n d,Nat.add_sub_cancel]
    have := Nat.choose_le_choose d (show n ≤ b by omega)
    omega

theorem pascal_lower (h : n ≤ a+3) (l : n ≤ b+1) (d : ℕ) :
    n.choose (d+1) ≤ a.choose (d+1) + 3*b.choose d := by
  have v := peel l d
  have w := peel (show n-1 ≤ b+1 by omega) d
  have z := peel (show n-1-1 ≤ b+1 by omega) d
  have := Nat.choose_le_choose (d+1) (show n-1-1-1 ≤ a by omega)
  omega

end Census
end ConjectureLab.Collatz
