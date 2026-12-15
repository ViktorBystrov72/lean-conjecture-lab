module

public import ConjectureLab.CollatzMismatchTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The whole reference word and the selected length by modular arithmetic
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem divide (h : Neighbor p u q v) (b : j < p) :
    slot p q j*u/p = rank (slot p q j) ∧ slot p q j*u%p=j := by
  rw [Nat.div_mod_unique (h.pos.trans h.short)]
  have c : slot p q j+p*(j*q/p)=j*q := Nat.mod_add_div _ _
  have l : rank (slot p q j)+j*q/p*u=j*v := by
    rw [slot_rank h b,Nat.sub_add_cancel (wraps h b)]
  refine ⟨?_,b⟩
  linarith only [congrArg (fun a => p*a) l,
    congrArg (fun a => a*u) c,congrArg (fun a => j*a) h.det]

theorem rank_formula (h : Neighbor p u q v) (a : i ≤ p) : rank i=i*u/p := by
  rcases a.eq_or_lt with rfl|b
  · rw [record_rank h.recd,Nat.mul_div_cancel_left u (h.pos.trans h.short)]
  have c := (divide h (Nat.mod_lt (i*u) (h.pos.trans h.short))).1
  rwa [slot_inverse h b,eq_comm] at c

theorem reference_formula (h : Neighbor p u q v) (a : i < p) :
    reference i = i*u/p+1-(i+1)*u/p := by
  rw [reference,rank_formula h a.le,rank_formula h a]

theorem mod_order (h : Neighbor p u q v) (a : i < p) (b : j < p) :
    residue i ≤ residue j ↔ i*u%p ≤ j*u%p := by
  have r := h.pos.trans h.short
  have f (t : ℕ) (l : t < p) : arc p u q v (t*u%p) = residue t := by
    rw [arc_eq h (Nat.mod_lt _ r),slot_inverse h l]
  rw [← f i a,← f j b,(arc_mono h).le_iff_le]

theorem mod_endpoint (h : Neighbor p u q v) (l : 0 < i) (a : i ≤ t) (b : t ≤ p) :
    residue i ≤ residue t ↔ i*u%p ≤ t*u%p := by
  rcases b.eq_or_lt with rfl|e
  · rcases a.eq_or_lt with rfl|g
    · simp
    have w : residue t < residue i := by
      rw [Palindrome.residue,record_rank h.recd]
      exact best h.recd g (Palindrome.residue_bounds l).1
    have z : 0 < i*u%t := by
      by_contra! c
      have r := slot_inverse h g
      rw [Nat.eq_zero_of_le_zero c] at r
      simp [slot] at r
      omega
    rw [Nat.mul_mod_right]
    exact iff_of_false w.not_ge z.not_ge
  exact mod_order h (a.trans_lt e) e

theorem pick_iff (h : Neighbor p u q v) (b : t ≤ p) :
    Pick t k ↔ 0 < k ∧ k ≤ t ∧ k*u%p ≤ t*u%p ∧
      ∀ j, 0 < j → j < k → t*u%p < j*u%p := by
  constructor
  · intro g
    exact ⟨g.pos,g.length,(mod_endpoint h g.pos g.length b).mp g.low,fun j l a =>
      lt_of_not_ge fun z => (g.earlier j l a).not_ge
        ((mod_endpoint h l (a.le.trans g.length) b).mpr z)⟩
  rintro ⟨l,c,g,w⟩
  exact ⟨l,c,(mod_endpoint h l c b).mpr g,fun j a d => lt_of_not_ge fun z =>
    (w j a d).not_ge ((mod_endpoint h a (d.le.trans c) b).mp z)⟩

end
end ConjectureLab.Collatz.Mismatch
