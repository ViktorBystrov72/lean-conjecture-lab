module

public import ConjectureLab.CollatzSparseErrors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sharp length examples and the short-cycle exception

The inputs one below and exactly at a power of two exhibit both
possible constant words. Powers of the length-two word at one show
why a genuine repetition must be allowed.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Sparse

noncomputable section

open Filter Finset

variable {k d t x u y s h D B m n p N : ℕ}
variable {z H r w l q : ℕ} {a b : ℤ}
variable {K W g i j : ℕ}

open Bernstein

theorem zero_bit (lt : i < h) : itinerary (2^h) i = false := by
  induction h generalizing i with
  | zero => omega
  | succ h ih =>
    cases i with
    | zero => simp [itinerary,orbit,pow_succ]
    | succ i =>
      have top : shortcut (2^(h+1)) = 2^h := by simp [shortcut,pow_succ]
      simpa only [itinerary,orbit,top] using ih (i:=i) (by omega)

theorem one_bit (lt : i < h) : itinerary (2^h-1) i = true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ h from lt)
  let n := 2^(i+1+j)-1
  have e : n+1 = 2^i*2*2^j := by
    rw [← pow_succ,← pow_add]
    exact Nat.sub_add_cancel (Nat.two_pow_pos _)
  have b := shortcut_odd_run (k:=i) (n:=n) (by
    rw [e,mul_assoc]
    exact dvd_mul_right _ _)
  rw [e,mul_assoc (2^i),mul_left_comm] at b
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) b
  have dv : 2 ∣ orbit shortcut i n+1 := by
    rw [eq]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  change decide (orbit shortcut i n % 2 ≠ 0) = true
  exact decide_eq_true (by omega)

theorem constant_word (ph : 0 < h) {c : Bool} (bits : ∀ i < h, itinerary x i = c) :
    Blocks 1 1 x h := by
  have r : Repeats 1 x h := fun i l => (bits i (by omega)).trans (bits (i+1) l).symm
  exact Block.piece ⟨1,h,by decide,le_rfl,ph,by simp,r.power (by simp)⟩

theorem sharp (ph : 0 < h) : Blocks 1 1 (2^h) h ∧ Blocks 1 1 (2^h-1) h :=
  ⟨constant_word ph (fun _ => zero_bit),constant_word ph (fun _ => one_bit)⟩

theorem cycle_example (pn : 0 < n) : Blocks 2 1 1 (2*n) ∧ Short 2 1 (2*n) := by
  have lap : orbit shortcut 2 1 = 1 := by decide
  have b : Power 1 2 n := by
    intro j _ i _
    rw [Periods.returns_mul lap j]
  exact ⟨Block.piece ⟨2,n,by decide,le_rfl,pn,rfl,b⟩,0,2,by decide,le_rfl,by omega,lap⟩

end
end Sparse
end ConjectureLab.Collatz
