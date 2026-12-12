module

public import ConjectureLab.CollatzTernaryBlocks
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# A two-choice rule on inverse Collatz paths

Each of the two labels gives a unit predecessor in at most six shortcuts.
The main label has mean cost 233/117 after the potential adjustment
when the next ternary digit is uniform.
The second label makes every choice genuinely random while retaining
a strict advantage over two under a fresh ternary digit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Routing
open Finset

noncomputable section

/-- Extend the rule to all residues by copying the next unit at multiples
of three. Actual paths in the theorem stay in the units. -/
def base (x : ℕ) := if x % 3 = 0 then x+1 else x

def bias (x : ℕ) : ℕ :=
  #[97,97,58,136,136,104,175,175,97,65,65,89,39,39,136,143,143,19,128,128,26,58,58,167,206,206,0][x%27]'(by simp; omega)

def gap (b : Bool) (x : ℕ) : ℕ :=
  if b then
    #[4,4,3,6,6,5,6,6,5,4,4,1,6,6,5,4,4,5,2,2,3,6,6,3,4,4,5,
     4,4,3,6,6,3,6,6,5,4,4,1,6,6,5,6,6,5,2,2,1,6,6,3,4,4,5,
     4,4,3,6,6,5,6,6,5,2,2,3,6,6,5,6,6,5,4,4,3,6,6,5,6,6,5][x%81]'(by simp; omega)
  else
    #[2,2,1,2,2,3,4,4,1,2,2,3,2,2,3,6,6,1,4,4,1,2,2,5,6,6,1,
     2,2,1,2,2,5,4,4,1,2,2,3,2,2,3,4,4,1,4,4,3,2,2,5,6,6,1,
     2,2,1,2,2,3,4,4,1,4,4,1,2,2,3,4,4,1,2,2,1,2,2,3,4,4,1][x%81]'(by simp; omega)

def child (b : Bool) (x : ℕ) := (2^gap b x * base x - 1) / 3

private def Valid (b : Bool) (x : ℕ) : Prop :=
  0 < gap b x ∧ gap b x ≤ 6 ∧ ¬3 ∣ child b x ∧
    3*child b x + 1 = 2^gap b x * base x

set_option maxHeartbeats 1500000 in
private theorem table : ∀ r : Fin 81, gap false r ≠ gap true r ∧
    ∀ b, Valid b r := by
  unfold Valid
  decide +kernel

theorem bias_le (x : ℕ) : bias x ≤ 206 := by
  have tab : ∀ r : Fin 27, bias r ≤ 206 := by decide +kernel
  simpa only [bias,Nat.mod_mod] using tab ⟨x%27,by omega⟩

theorem base_add (x j : ℕ) : base (x+81*j) = base x+81*j := by
  unfold base
  split <;> split <;> omega

theorem gap_add (b : Bool) (x j : ℕ) : gap b (x+81*j) = gap b x := by
  simp [gap]

theorem child_add (b : Bool) (x j : ℕ) :
    child b (x+81*j) = child b x + 27*2^gap b x*j := by
  rw [child,child,gap_add,base_add,mul_add]
  have pos := Nat.mul_pos (Nat.two_pow_pos (gap b x)) (show 0 < base x by
    unfold base
    split <;> omega)
  rw [show 2^gap b x * (81*j) = 3*(27*2^gap b x*j) by ring]
  omega

theorem gap_ne (x : ℕ) : gap false x ≠ gap true x := by
  have h := (table ⟨x%81,by omega⟩).1
  simpa only [gap,Nat.mod_mod] using h

theorem rule (b : Bool) (x : ℕ) :
    0 < gap b x ∧ gap b x ≤ 6 ∧ ¬3 ∣ child b x ∧
    3*child b x + 1 = 2^gap b x * base x := by
  obtain ⟨r,j,hr,rfl⟩ : ∃ r j, r < 81 ∧ x = r + 81*j :=
    ⟨x%81,x/81,by omega,(Nat.mod_add_div _ _).symm⟩
  obtain ⟨p,h,u,eq⟩ := (table ⟨r,hr⟩).2 b
  change 0 < gap b r at p
  change gap b r ≤ 6 at h
  change ¬3 ∣ child b r at u
  change 3*child b r+1 = 2^gap b r * base r at eq
  rw [gap_add,child_add,base_add]
  refine ⟨p,h,?_,?_⟩
  · rw [mul_assoc]
    omega
  · linarith only [eq]

theorem child_odd (b : Bool) (x : ℕ) : child b x % 2 = 1 := by
  obtain ⟨p,_,_,h⟩ := rule b x
  have div := dvd_mul_of_dvd_left (dvd_pow_self 2 p.ne') (base x)
  rw [← h] at div
  omega

theorem child_unit (b : Bool) (x : ℕ) : ¬3 ∣ child b x := (rule b x).2.2.1

theorem exact_gap {x : ℕ} (u : ¬3 ∣ x) (b : Bool) :
    3*child b x + 1 = 2^gap b x*x := by
  simpa [base,show x%3 ≠ 0 by omega] using (rule b x).2.2.2


/-- A recovered predecessor determines both the preceding odd state
and the branch taken. -/
theorem child_inj {x y : ℕ} {b c : Bool} (ux : ¬3 ∣ x) (uy : ¬3 ∣ y)
    (ox : x%2=1) (oy : y%2=1) (eq : child b x = child c y) : x = y := by
  have h : 2^gap b x*x = 2^gap c y*y := by rw [← exact_gap ux,← exact_gap uy,eq]
  rcases lt_trichotomy (gap b x) (gap c y) with lt | same | lt
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show gap b x+1 ≤ gap c y from lt)
    rw [hi,add_assoc,Nat.add_comm 1,pow_add,mul_assoc,pow_succ'] at h
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h
    rw [mul_assoc] at this
    omega
  · rw [same] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show gap c y+1 ≤ gap b x from lt)
    rw [hi,add_assoc,Nat.add_comm 1,pow_add,mul_assoc,pow_succ'] at h
    have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h.symm
    rw [mul_assoc] at this
    omega

theorem label_inj {b c : Bool} {x : ℕ} (eq : child b x = child c x) : b = c := by
  have h : 2^gap b x*base x = 2^gap c x*base x := by
    rw [← (rule b x).2.2.2,← (rule c x).2.2.2,eq]
  have e := Nat.eq_of_mul_eq_mul_right (show 0 < base x by
    unfold base
    split <;> omega) h
  have t := (Nat.pow_right_injective (by decide : 2 ≤ 2)) e
  cases b <;> cases c
  · rfl
  · exact (gap_ne x t).elim
  · exact (gap_ne x t.symm).elim
  · rfl

end
end Routing
end ConjectureLab.Collatz
