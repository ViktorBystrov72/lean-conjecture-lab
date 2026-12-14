module

public import ConjectureLab.CollatzCutFloor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Closed paths and their vertex sets

Every vertex of a nonempty closed path can continue indefinitely under the
same lower bound. The path need not be simple.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Cuts
open Finset

noncomputable section

open Choices

variable {A B : ℕ → Prop} {m x y t d b j e f z : ℕ}

theorem Passage.head (path : Passage A x t d b y) : A x := by
  induction path <;> assumption

theorem Passage.tail (path : Passage A x t d b y) : A y := by
  cases path <;> assumption

theorem Passage.change (path : Passage A x t d b y) (sub : ∀ i, A i → B i) :
    Passage B x t d b y := by
  induction path with
  | start a => exact .start (sub _ a)
  | binary _ move a ih => exact .binary ih move (sub _ a)
  | ternary _ a ih => exact .ternary ih (sub _ a)

theorem Passage.then_path (left : Passage A x t d b y) (right : Passage A y j e f z) :
    Passage A x (t+j) (d+e) (b+f) z := by
  induction right with
  | start => exact left
  | binary _ move a ih =>
    rw [← Nat.add_assoc d]
    exact .binary ih move a
  | ternary _ a ih => exact .ternary ih a

theorem Passage.support (path : Passage A x t d b y) :
    ∃ S : ℕ → Prop, (S x ∨ (x = y ∧ t+b = 0)) ∧
      ∀ i, S i → A i ∧ ∃ j, Move i j ∧ (S j ∨ j = y) := by
  induction path with
  | start => exact ⟨fun _ => False, .inr ⟨rfl, rfl⟩, fun _ a => a.elim⟩
  | @binary t d b y z path move _ ih =>
    obtain ⟨S, first, more⟩ := ih
    refine ⟨fun i => S i ∨ i = y, .inl (first.imp_right And.left), ?_⟩
    rintro i (si | rfl)
    · obtain ⟨a,j,step,hj⟩ := more i si
      exact ⟨a,j,step,.inl hj⟩
    · exact ⟨path.tail,z,.inl move,.inr rfl⟩
  | @ternary t d b y path _ ih =>
    obtain ⟨S, first, more⟩ := ih
    refine ⟨fun i => S i ∨ i = y, .inl (first.imp_right And.left), ?_⟩
    rintro i (si | rfl)
    · obtain ⟨a,j,step,hj⟩ := more i si
      exact ⟨a,j,step,.inl hj⟩
    · exact ⟨path.tail,_,.inr rfl,.inr rfl⟩

theorem Passage.prefix_live (path : Passage (fun i => m ≤ i) x t d b y) (alive : Live m y) :
    Passage (Live m) x t d b y := by
  induction path with
  | start => exact .start alive
  | binary path move _ ih =>
    exact .binary (ih (alive.prepend (.inl move) path.tail)) move alive
  | ternary path _ ih =>
    exact .ternary (ih (alive.prepend (.inr rfl) path.tail)) alive

theorem Passage.closed_live (path : Passage (fun i => m ≤ i) x t d b x) (pos : 0 < t+b) :
    Passage (Live m) x t d b x := by
  obtain ⟨S, first, more⟩ := path.support
  have sx : S x := first.resolve_right (fun h => pos.ne' h.2)
  refine path.prefix_live ⟨S, sx, ?_⟩
  intro i si
  obtain ⟨hi,j,step,sj⟩ := more i si
  exact ⟨hi,j,step,sj.elim id (fun e => e.symm ▸ sx)⟩

theorem Passage.scale_le (path : Passage A x t d b y) :
    3^d*(x+1) ≤ 2^t*3^b*(y+1) := by
  induction path with
  | start => simp
  | @binary t d b y z _ move _ ih =>
    calc
      _ = 3^rise y z * (3^d*(x+1)) := by rw [pow_add]; ring
      _ ≤ 3^rise y z * (2^t*3^b*(y+1)) := Nat.mul_le_mul_left _ ih
      _ = 2^t*3^b*(3^rise y z * (y+1)) := by ring
      _ ≤ 2^t*3^b*(2*(z+1)) := Nat.mul_le_mul_left _ (rise_bounds move).2
      _ = _ := by rw [pow_succ]; ring
  | @ternary t d b y _ _ ih =>
    refine ih.trans ?_
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_assoc _ 3]
    exact Nat.mul_le_mul_left _ (by omega)

theorem Passage.strict (path : Passage A x t d b x) (pos : 0 < t) :
    3^d < 2^t*3^b := by
  have h := Nat.le_of_mul_le_mul_right path.scale_le (Nat.succ_pos _)
  have e : 2 ∣ 2^t * 3^b := dvd_mul_of_dvd_left (dvd_pow_self 2 pos.ne') _
  refine lt_of_le_of_ne h (fun he => ?_)
  rw [← he] at e
  rw [Nat.dvd_iff_mod_eq_zero, Nat.pow_mod] at e
  simp at e


end
end Cuts
end ConjectureLab.Collatz
