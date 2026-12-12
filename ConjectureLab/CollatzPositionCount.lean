module

public import ConjectureLab.CollatzPositionClock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Counting the position sums

Each possible offset can be read on a t-bit representative of the
corresponding parity word. This gives a finite test and a binomial
obstruction for reaching every target from a prescribed residue.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {a d t w : ℕ}

def value (t y : ℕ) := 2^t*orbit shortcut t y - 3^oddSteps t y*y

theorem Pattern.bits (p : Pattern t d w) :
    ∃ y < 2^t, oddSteps t y = d ∧ value t y = w := by
  obtain ⟨v,_,e⟩ := Routing.mod_solve d (2^t) 0 (Routing.pow32 _ _) w
  rw [zero_add] at e
  obtain ⟨z,q,_,f⟩ := p.realize (a := 0) (b := 0) (v := v) (by simpa using e.symm)
  obtain ⟨l,r,h⟩ := shortcut_digit_split t z
  rw [q.2] at l
  rw [q.1,q.2] at r h
  refine ⟨z%2^t,Nat.mod_lt _ (Nat.two_pow_pos _),l,?_⟩
  have g := Nat.div_add_mod z (2^t)
  rw [h] at g
  have b := Nat.div_add_mod v (3^d)
  rw [value,r,l]
  have u : 3^d*(z%2^t)+w = 2^t*(v%3^d) := by
    linarith only [congrArg (fun i => 3^d*i) g,congrArg (fun i => 2^t*i) b,f]
  omega

theorem pattern_value (t y : ℕ) : Pattern t (oddSteps t y) (value t y) := by
  obtain ⟨w,p,q⟩ := of_path (show Path t (oddSteps t y) y (orbit shortcut t y) from ⟨rfl,rfl⟩)
  rwa [show value t y=w by unfold value; omega]

theorem finite_test :
    Cover a d t ↔ ∀ w < 3^(a+d), ¬3 ∣ w →
      ∃ y < 2^t, oddSteps t y = d ∧ value t y ≡ w [MOD 3^(a+d)] := by
  constructor
  · intro h w _ u
    obtain ⟨x,p,f⟩ := h w u
    obtain ⟨y,l,r,b⟩ := p.bits
    exact ⟨_,l,r,by rw [b]; exact f⟩
  · intro h w u
    by_cases z : a+d=0
    · obtain rfl : d=0 := by omega
      exact ⟨0,.nil _,by simp [Nat.ModEq,z,Nat.mod_one]⟩
    have e := Nat.mod_modEq w (3^(a+d))
    have v := mt (e.dvd_iff (dvd_pow_self 3 z)).mp u
    obtain ⟨y,_,r,b⟩ := h _ (Nat.mod_lt _ (by positivity)) v
    exact ⟨_,r ▸ pattern_value t y,b.trans e⟩

/-- A common time requires enough positions to cover every unit
at the combined precision. -/
theorem Cover.binomial (p : Cover a d t) (l : 0 < a+d) :
    width (a+d) ≤ t.choose d := by
  obtain ⟨h,f⟩ : ∃ h, a+d=h+1 := ⟨a+d-1,by omega⟩
  let s := (range (2^t)).filter fun y => oddSteps t y=d
  have sub : (range (period h)).image Frontier.code ⊆ s.image (fun y => value t y % 3^(h+1)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨w,q,e⟩ := p _ (code_unit i)
    obtain ⟨y,b,r,c⟩ := q.bits
    rw [f] at e
    refine mem_image.mpr ⟨y,mem_filter.mpr ⟨mem_range.mpr b,r⟩,?_⟩
    rw [c]
    exact Eq.trans e (Nat.mod_eq_of_lt (code_lt (mem_range.mp hi)))
  have q := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ code_inj,card_range] at q
  rw [f,width,Nat.succ_sub_one,← parity_classes]
  exact q

theorem clock_count (a : ℕ) (hd : 0 < d) :
    width (a+d) ≤ (clock a d).choose d :=
  (clock_covers a hd).binomial (by omega)

end
end Positions
end ConjectureLab.Collatz
