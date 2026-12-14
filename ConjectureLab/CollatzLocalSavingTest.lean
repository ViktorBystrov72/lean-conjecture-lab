module

public import ConjectureLab.CollatzBinaryEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
public import ConjectureLab.CollatzSavingFrequency

/-!
# A single pair of binary blocks suffices for the saving test

The threshold for s depends on the two blocks alone. If there is a
least exception, a start of comparable size with these blocks fails
every test from that threshold on.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Savings
open Finset

noncomputable section

open Partners Frontier

variable {m r c T t v n y d : ℕ}

/-- Both prescribed blocks may be far apart. -/
def Ends (m r c n : ℕ) : Prop := n%2^r = c ∧ ∃ l : ℕ, n/2^l = m

theorem time_bound (p : Path t d y v) : y ≤ 2^t*v := by
  have h := (shortcut_envelope t y).1
  rw [p.1] at h
  exact (Nat.le_mul_of_pos_left y (by positivity)).trans h

theorem path_positive (u : ¬3 ∣ v) (p : Path t d y v) : 0 < y := by
  by_contra! l
  have e := image_of_path p
  rw [show y = 0 by omega,zero_image] at e
  exact (Nat.mul_pos (Nat.two_pow_pos _) (show 0 < v by omega)).ne e

/-- A uniform transfer from a missed start into any fixed pair of blocks. -/
theorem transfer (pm : 0 < m) (hc : c < 2^r) :
    ∃ A : ℕ, 0 < A ∧ ∀ n, 0 < n → ¬ReachesOne step n →
      ∃ y, 0 < y ∧ Ends m r c y ∧ y ≤ 2^A*n ∧ ¬ReachesOne step y := by
  obtain ⟨T,h⟩ := common_time pm hc
  refine ⟨T+2,by omega,fun n pn miss => ?_⟩
  obtain ⟨i,e⟩ := odd_clock pn 1
  have u := unit_target (show 0 < oddSteps i n by omega)
  obtain ⟨y,d,l,p,b,f⟩ := h T le_rfl _ u
  refine ⟨y,path_positive u p,⟨b,l,f⟩,?_,fun reach =>
    miss (reachesOne_of_shortcut_meeting p.1.symm reach)⟩
  have b₁ := slow pn miss 1
  rw [← e,restore,e,pow_one,pow_one] at b₁
  have b₂ := Nat.le_mul_of_pos_left (orbit shortcut i n) (Nat.two_pow_pos i)
  rw [pow_add,mul_assoc]
  exact (time_bound p).trans (Nat.mul_le_mul_left _ (by omega))

/-- For any prescribed leading and trailing digits there is a fixed
delay after which one success per selected input suffices. The delay
can be increased arbitrarily without affecting the equivalence. -/
theorem collatz_iff_ends (pm : 0 < m) (hc : c < 2^r) :
    ∃ S : ℕ, 0 < S ∧ ∀ K ≥ S,
      (CollatzConjecture ↔ ∀ y, 0 < y → Ends m r c y → ∃ s ≥ K, Pass s y) := by
  obtain ⟨A,hA,h⟩ := transfer pm hc
  refine ⟨5*A,by omega,fun K hK => ⟨?_,?_⟩⟩
  · intro a y py _
    obtain ⟨s,_,e⟩ := eventual py (a y py)
    exact ⟨K+s,by omega,e _ (by omega)⟩
  · intro a n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro pn
      by_contra miss
      obtain ⟨y,py,l,up,bad⟩ := h n pn miss
      obtain ⟨s,hs,p⟩ := a y py l
      obtain ⟨z,e⟩ := p
      have pz := source_pos py e
      have q := (contracts py bad (by omega : 0 < s) e).trans_le (Nat.pow_le_pow_left up 5)
      rw [mul_pow,← pow_mul,Nat.mul_comm A] at q
      have lt : z < n := by
        by_contra! le
        exact q.not_ge (Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_le_pow_left le 5))
      exact witness_miss py bad e (ih z lt pz)

end
end Savings
end ConjectureLab.Collatz
