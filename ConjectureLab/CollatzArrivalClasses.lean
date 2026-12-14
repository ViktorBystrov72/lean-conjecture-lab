module

public import ConjectureLab.CollatzArrivalRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact first-arrival times within a partner class

On the component of one, t-2d is the class label for any visit
with t shortcuts and d odd inputs. Every integer label occurs.
At each sufficiently large d the label determines the exact time
and disjoint intervals with that first-arrival time exist.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Fusion
open Finset

noncomputable section

open Partners Savings

open Frontier Positions

variable {t s a i d e k n m r D b L : ℕ}

theorem one_image (p : Path t d n 1) : orbit grow d n = 2^t := by
  simpa using image_of_path p

theorem same_one (p : Path t d n 1) (q : Path s e m 1) :
    Same n m ↔ t+2*e=s+2*d := by
  have hn : orbit grow (d+e) n = 2^(t+2*e) := by
    rw [grow_add,one_image p,grow_powers]
  have hm : orbit grow (d+e) m = 2^(s+2*d) := by
    rw [add_comm,grow_add,one_image q,grow_powers]
  constructor
  · intro h
    have f := h.iterate (d+e)
    rw [hn,hm] at f
    obtain ⟨j,g⟩ := f
    rw [grow_powers,grow_powers] at g
    exact Nat.add_right_cancel (Nat.pow_right_injective (by decide : 2 ≤ 2) g)
  · exact fun l => ⟨d+e,by rw [hn,hm,l]⟩

/-- The label is i-2a. The nonnegative parameters allow both
signs without a truncated subtraction. -/
def Label (i a n : ℕ) : Prop := ∃ t d, Path t d n 1 ∧ t+2*a=i+2*d

theorem Label.class (p : Label i a n) (q : Label i a m) : Same n m := by
  obtain ⟨_,_,f,h⟩ := p
  obtain ⟨_,_,g,l⟩ := q
  exact (same_one f g).mpr (by omega)

theorem Label.transport (p : Label i a n) (h : Same n m) : Label i a m := by
  obtain ⟨t,d,g,l⟩ := p
  obtain ⟨e,q⟩ := h
  have f : orbit grow (d+e) m = 2^(t+2*e) := by
    rw [add_comm,grow_add,← q,← grow_add,add_comm,grow_add,one_image g,grow_powers]
  have pm : 0 < m := by
    by_contra! r
    rw [show m=0 by omega,zero_image] at f
    exact (Nat.two_pow_pos _).ne f
  exact ⟨_,_,path_to_odd pm (by rw [mul_one]; exact f :
    orbit grow (d+e) m=2^(t+2*e)*1) (by decide),by omega⟩

theorem Label.first_iff (p : Label i a n) (q : First t d m 1) :
    Same n m ↔ t+2*a=i+2*d := by
  obtain ⟨s,e,f,h⟩ := p
  rw [same_one f q.1]
  omega

theorem reaches_iff_label : ReachesOne step n ↔ ∃ i a, Label i a n := by
  rw [reachesOne_iff_shortcut]
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t,oddSteps t n,t,_,⟨h,rfl⟩,rfl⟩
  · rintro ⟨_,_,t,_,p,_⟩
    exact ⟨t,p.1⟩

theorem depth_width (r D b : ℕ) : rowDepth r D b ≤ rowWidth r D b := by
  unfold rowDepth rowWidth widthBits period
  have := Nat.pow_pos (by decide : 0 < 3) (n := depth (digits r D) D)
  omega

/-- The time condition is necessary for membership in the
chosen class. Conversely all sufficiently large depths on the line
support the entire set of prescribed first arrivals. -/
theorem label_rows (a : ℕ) :
    ∃ A : ℕ, ∀ {i d k L r D b : ℕ}, 2 ≤ L → rowWidth r D b ≤ k →
      A+210*(k+L) ≤ d → ∃ t, t+2*a=i+2*d ∧ Rows t d 1 k L r D b := by
  obtain ⟨K,h⟩ := rows_uniform
  refine ⟨210*(K+2*a),?_⟩
  intro i d k L r D b l w hi
  exact ⟨i+2*d-2*a,by omega,h (by decide) l ((depth_width _ _ _).trans (by omega)) w
    (by unfold Routing.clock; omega)⟩

theorem all_labels (i a : ℕ) : ∃ n, Label i a n := by
  obtain ⟨A,f⟩ := label_rows a
  obtain ⟨t,e,h⟩ := f (i := i) (by decide : 2 ≤ 2)
    (le_refl (rowWidth 0 0 0)) le_rfl
  obtain ⟨n,p⟩ := h.cover
  exact ⟨n,_,_,p,e⟩

end
end Fusion
end ConjectureLab.Collatz
