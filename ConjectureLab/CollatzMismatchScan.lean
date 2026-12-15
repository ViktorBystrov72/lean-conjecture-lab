module

public import ConjectureLab.CollatzMismatchDecode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The deterministic observation on a positive integer
-/

@[expose] public section
namespace ConjectureLab.Collatz.Mismatch

open Filter Finset LeadTrit Real Periods RecordSteps
open Palindrome (rank residue ones)

noncomputable section

variable {x y t d s i j k m n p q u v r w : ℕ}

theorem Schedule.unique {p' u' q' v' : ℕ} (h : Schedule n p u q v)
    (g : Schedule n p' u' q' v') : p=p' ∧ u=u' ∧ q=q' ∧ v=v' := by
  obtain ⟨rfl,rfl⟩ := h.first.unique g.first
  have e : p=p' := le_antisymm
    (le_of_not_gt fun z => g.pair.short.not_ge (h.pair.no_middle z g.pair.recd))
    (le_of_not_gt fun z => h.pair.short.not_ge (g.pair.no_middle z h.pair.recd))
  subst p'
  exact ⟨rfl,Peaks.record_unique h.pair.recd g.pair.recd,rfl,rfl⟩

theorem Schedule.scan (h : Schedule n p u q v) (a : 0 < x) (b : x ≤ n) :
    ∃ j k, Frame n p x (chooseShift x p u q v) j k := by
  obtain ⟨s,y,o,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd a.ne' 2 (by decide)
  have l : 0 < y := by omega
  have c : y ≤ n := (Nat.le_mul_of_pos_left y (by positivity : 0 < 2^s)).trans (e ▸ b)
  let w := chooseShift x p u q v
  have f : Peak y p (w+s) := by rw [shift_eq h l e b]; exact chosen h.pair l
  obtain ⟨g,d⟩ := f.lift h l e b
  rw [Nat.add_sub_cancel] at d
  obtain ⟨t,i,z,m⟩ := h.stop (by omega) c f
  obtain ⟨k,hk⟩ := pick m.pos
  have u := f.large h l
  rw [d] at u m
  have r : t=w+(t-w-1)+1 := by omega
  rw [r] at z m hk
  exact ⟨_,_,a,by change 3 ≤ w; omega,u,z,m,hk⟩

theorem Frame.unique {j' k' : ℕ} (f : Frame n p x w j k) (g : Frame n p x w j' k') :
    j=j' ∧ k=k' := by
  rcases lt_trichotomy j j' with e|e|e
  · have t := g.matching e
    have := f.change
    omega
  · subst j'
    exact ⟨rfl,f.suffix.unique g.suffix⟩
  have t := f.matching e
  have := g.change
  omega

theorem Frame.power (f : Frame n p (2^s) w j k) :
    j=s+1 ∧ k=5 ∧ orbit shortcut (j+1) (2^s) = 1 := by
  have l := f.lower
  rw [Nat.log_pow (by decide)] at l
  have a := f.shift
  have g : orbit shortcut (w+s-3) (2^w*2^s) = 8 := by
    rw [← pow_add,← mul_one (2^(w+s)),during_halves _ _ _ (by omega),
      show w+s-(w+s-3)=3 by omega]
    rfl
  have v : Palindrome.Minimal 5 (orbit shortcut (w+s-3) (2^w*2^s)) :=
    (Palindrome.at5 (by rw [g]; decide)).mpr (Or.inr g)
  obtain ⟨b,c⟩ := (f.stop.locate (by omega : w+s-3+5 ≤ w+j+1)).mp v
  refine ⟨by omega,f.suffix.unique c,?_⟩
  rw [show j+1=s+2 by omega,shortcut_orbit_add,← mul_one (2^s),(Partners.halves _ _).1]
  rfl

end
end ConjectureLab.Collatz.Mismatch
