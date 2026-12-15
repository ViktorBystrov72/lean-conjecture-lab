module

public import ConjectureLab.CollatzDualCommon
public import ConjectureLab.CollatzQueryOptimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint intervals with identical infinite readings at every positive input
-/

@[expose] public section
namespace ConjectureLab.Collatz.BinaryReadings

open Filter Finset LeadTrit Partners Real Periods
open Palindrome (rank residue ones ones_step ones_add ones_sum)

noncomputable section

variable {x y z t d s i j k m n p q u v r w a b c : ℕ}

open Census Frontier
variable {L M : ℕ}

theorem replicate (p : 0 < M) (r L : ℕ) :
    ∃ t d f, 2 ≤ t ∧ 0 < d ∧ Copies L M r t d f ∧
      ∀ x, 0 < x → ∀ i ≤ L, reading (f x+i) = reading (f x) := by
  classical
  obtain ⟨a,l,_,w⟩ := Fusion.pattern (by decide : 0 < 2^0) (L+(M-1))
  let s := Fusion.depth 0 (L+(M-1))
  let d := oddSteps s a+1
  let k := period d
  let t := 4+(s+k+2)
  have v (x : ℕ) (h : 0 < x) : 0 < 2^4*x := by positivity
  choose! g hg using fun x (h : 0 < x) => anchor_exists l (v x h)
  let u := fun x => Census.offset M r (g x)
  let f := fun x => g x+u x
  have hi (x i) (h : i ≤ L) : u x+i ≤ L+(M-1) := by
    have c : u x < M := (offset_spec p _ _).1
    omega
  have lower (x) (h : 0 < x) : 2^s*(2^4*x) ≤ g x :=
    anchor_lower l (v x h) (hg x h) (anchor_room _)
  refine ⟨t,d,f,by unfold t; omega,Nat.succ_pos _,⟨fun {x} _ => (offset_spec p r (g x)).2,
    ?_,?_,?_,?_⟩,?_⟩
  · intro x h
    have e := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^s)).trans (lower x h)
    exact (Nat.le_mul_of_pos_left x (Nat.two_pow_pos 4)).trans (e.trans (Nat.le_add_right _ _))
  · intro x h
    have b := (anchor_copy l w (v x h) (hg x h) (hi x L le_rfl)).1
    rw [← add_assoc] at b
    apply b.trans
    rw [show t-2=s+k+4 by unfold t; omega,pow_add 2 (s+k)]
    change 2^(s+k)*5*(2^4*x) ≤ _
    exact le_of_eq (by ring)
  · intro x y h q i b j c e
    unfold f at e
    rw [add_assoc,add_assoc (g y)] at e
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 4)
      (anchor_apart l w (hg x h) (hg y q) (hi x i b) (hi y j c) e)
  · intro x h i b
    unfold f
    rw [add_assoc]
    simpa only [zero_add] using
      (power_translation 4 x).trans (anchor_copy l w (v x h) (hg x h) (hi x i b)).2
  intro x h i b
  have m := (cylinder_mem l).mp (hg x h)
  have q := w.congr (m.1.trans (Nat.mod_eq_of_lt l).symm)
  have e : 9*2^s ≤ g x := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (by norm_num; omega : 9 ≤ 2^4*x)).trans (lower x h)
  unfold f
  rw [add_assoc]
  exact (agree (q _ (hi x i b)) e).symm.trans (agree (q _ (hi x 0 (by omega))) e)

end
end ConjectureLab.Collatz.BinaryReadings
