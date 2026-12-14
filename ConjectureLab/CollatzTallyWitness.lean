module

public import ConjectureLab.CollatzTallyCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A gap of 38 on true paths at arbitrary heights

Start at 189 times a positive power of three times the 38th
power of two. The next 38 moves are exact halvings. Endpoint
levels show that only the initial input is counted before time 38.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Tally
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation

variable {a i : ℕ}

def block (a i : ℕ) := 2^(38-i)*(189*3^(a+1))

theorem block_step (lt : i < 38) (a : ℕ) :
    block a i = 2 * block a (i+1) := by
  unfold block
  rw [show 38-i=38-(i+1)+1 by omega,pow_succ',mul_assoc]

theorem block_true (a i : ℕ) (hi : i ≤ 38) : orbit shortcut i (block a 0) = block a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [shortcut_orbit_add,ih (by omega),block_step (by omega)]
    change shortcut (2*block a (i+1)) = _
    simp [shortcut]

theorem block_large (a i : ℕ) : 297 ≤ block a i := by
  have h : 3 ≤ 3^(a+1) := Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ a+1 by omega)
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

theorem block_code (a : ℕ) :
    block a 0/3^(24+(a+1)) = ref 6+1 ∧ block a 38/3^(a+1) = ref 25+1 := by
  have e : block a 0 = 3^(a+1)*(2^38*189) := by
    unfold block; rw [Nat.sub_zero]; ring
  have f : block a 38 = 3^(a+1)*189 := by simp [block,Nat.mul_comm]
  rw [e,Nat.add_comm 24,pow_add 3 (a+1) 24,Nat.mul_div_mul_left _ _ (by positivity),
    f,Nat.mul_div_cancel_left _ (by positivity)]
  decide +kernel

theorem block_only (a : ℕ) : total ref 27 (block a) 38 = 1 := by
  have walk (i : ℕ) (hi : i < 38) : Allowed (block a i) (block a (i+1)) :=
    .inl (by rw [block_step hi]; omega)
  have w : weight (block a) 38 = 0 := by
    apply sum_eq_zero
    intro i hi
    have := block_step (mem_range.mp hi) a
    simp [rise,show block a (i+1)=block a i/2 by omega]
  have c := count reference.toLap (fun i _ => high_ref (block_large a i)) walk
  rw [w] at c
  have start := code_level reference (high_ref (block_large a 0)) (by decide : 6 < 27)
    (by decide) (block_code a).1
  have finish := code_level reference (high_ref (block_large a 38)) (by decide : 25 < 27)
    (by decide) (block_code a).2
  have x := level reference (by decide : 6 ≤ 27)
  have y := level reference (by decide : 25 ≤ 27)
  rw [show weight ref 6 = 5 by decide +kernel] at x
  rw [show weight ref 25 = 17 by decide +kernel] at y
  omega

theorem block_endpoints (a : ℕ) : Visit (block a 0) ∧ Visit (block a 38) :=
  ⟨visit_iff.mpr ⟨6,by decide,by decide,_,(block_code a).1⟩,
    visit_iff.mpr ⟨25,by decide,by decide,_,(block_code a).2⟩⟩

theorem block_gap (a : ℕ) (pos : 0 < i) (lt : i < 38) : ¬Visit (block a i) := by
  classical
  have e := block_only a
  rw [size reference] at e
  obtain ⟨j,eq⟩ := card_eq_one.mp e
  have unique (k : ℕ) (lk : k < 38) (v : Visit (block a k)) : k=j := by
    apply mem_singleton.mp
    rw [← eq]
    exact mem_filter.mpr ⟨mem_range.mpr lk,visit_iff.mp v⟩
  intro hit
  exact pos.ne ((unique 0 (by decide) (block_endpoints a).1).trans (unique i lt hit).symm)

end
end Tally
end ConjectureLab.Collatz
