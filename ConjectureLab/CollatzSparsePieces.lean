module

public import ConjectureLab.CollatzSparseCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cut a periodic segment at an arbitrary time

Each substring of a power of a short word still has that word length
as a period. It splits into full copies of its first period and a
possible remainder. At most two pieces suffice on either side.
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

def Repeats (p x t : ℕ) : Prop :=
  ∀ i, i+p < t → itinerary x i = itinerary x (i+p)

theorem shift_bit (x t i : ℕ) :
    itinerary (orbit shortcut t x) i = itinerary x (t+i) := by
  simp only [itinerary,shortcut_orbit_add]

theorem Power.repeats (e : Power x p n) (pp : 0 < p) : Repeats p x (p*n) := by
  intro i lt
  have low := Nat.div_add_mod i p
  have r := Nat.mod_lt i pp
  have j : i/p+1 < n := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rw [Nat.mul_succ]
    omega
  have a := e (i/p) (by omega) (i%p) r
  have b := e (i/p+1) j (i%p) r
  rw [shift_bit,low] at a
  rw [shift_bit,Nat.mul_succ,show p*(i/p)+p+i%p=i+p by omega] at b
  exact a.symm.trans b

theorem Repeats.fragment (e : Repeats p x t) (le : s+r ≤ t) :
    Repeats p (orbit shortcut s x) r := by
  intro i l
  rw [shift_bit,shift_bit,← add_assoc]
  exact e _ (by omega)

theorem Repeats.power (e : Repeats p x t) (le : p*n ≤ t) : Power x p n := by
  intro j lt i l
  rw [shift_bit]
  induction j with
  | zero => simp
  | succ j ih =>
    have hi : p*(j+1+1) ≤ t := (Nat.mul_le_mul_left p lt).trans le
    rw [Nat.mul_succ,show p*j+p+i=p*j+i+p by omega]
    exact (ih (by omega)).trans (e _ (by rw [Nat.mul_succ,Nat.mul_succ] at hi; omega))

theorem one_block (pt : 0 < t) (le : t ≤ l) (x : ℕ) : Block l x t := by
  refine ⟨t,1,pt,le,by decide,by simp,?_⟩
  intro j lt i _
  rw [show j=0 by omega]
  simp [orbit]

theorem Block.piece (e : Block l x t) : Blocks l 1 x t := by
  simpa only [zero_add] using (Blocks.step (Blocks.nil x) e)

theorem Repeats.pieces (e : Repeats p x t) (pp : 0 < p) (pl : p ≤ l) :
    ∃ k ≤ 2, Blocks l k x t := by
  have r := Nat.mod_lt t pp
  have h := Nat.div_add_mod t p
  have full : ∃ k ≤ 1, Blocks l k x (p*(t/p)) := by
    rcases Nat.eq_zero_or_pos (t/p) with z|pos
    · rw [z,mul_zero]
      exact ⟨0,by decide,.nil x⟩
    exact ⟨1,le_rfl,Block.piece ⟨p,t/p,pp,pl,pos,rfl,e.power (Nat.mul_div_le _ _)⟩⟩
  obtain ⟨k,le,b⟩ := full
  rcases Nat.eq_zero_or_pos (t%p) with z|pos
  · rw [z,add_zero] at h
    exact ⟨k,by omega,h ▸ b⟩
  · exact ⟨k+1,by omega,h ▸ (Blocks.step b (one_block pos (r.le.trans pl) _))⟩

end
end Sparse
end ConjectureLab.Collatz
