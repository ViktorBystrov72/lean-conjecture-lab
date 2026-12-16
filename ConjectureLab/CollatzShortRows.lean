module

public import ConjectureLab.CollatzShortTails
import Mathlib.Tactic.Ring

/-!
# All four progressions with twenty short gaps and a smaller partner
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Partners Frontier Savings DyadicMin

variable {a c d s t x y z : ℕ}

/-- The two clocks to the nineteenth odd endpoint are forced to agree. -/
private theorem final_gap (p : Short (d+1) t x z) (q : Short d s x y) :
    ∃ g, (g=1 ∨ g=2) ∧ t=s+g ∧ 3*y+1=2^g*z := by
  cases p with
  | last r h e _ =>
    obtain ⟨rfl,rfl⟩ := odd_pow_unique r.spec.2.1 q.spec.2.1
      ((image_of_path r.spec.2.2).symm.trans (image_of_path q.spec.2.2))
    exact ⟨_,h,rfl,e⟩

/-- A row gives the least start, shortcut time and least odd endpoint. -/
def Row (a s c t x z : ℕ) : Prop :=
  ∃ i, t=s ∧ x=2^(s+1)*i+a ∧ z=3^20*(2*i)+c

private theorem Row.loss (q : Row a s c t x z) (p : Short 20 s a c) (b : Blocked a) :
    Short 20 t x z ∧ Drop 20 x := by
  obtain ⟨i,rfl,rfl,rfl⟩ := q
  exact ⟨p.shift i,p.shift_drop b.first.1 i⟩

/-- Cancel the odd slope modulo the extra binary digits fixed by the last gap. -/
private theorem index_form {i g m : ℕ} (e : 3*(3^19*(2*i)+m)+1=2^g*z)
    (o : ¬2 ∣ z) (r : ℕ) (l : r < 2^g)
    (b : 3*(3^19*(2*r)+m)+1 ≡ 2^g [MOD 2^(g+1)]) :
    ∃ j, i = 2^g*j+r := by
  have h : z ≡ 1 [MOD 2] := by change z%2=1; omega
  have f := h.mul_left' (2^g)
  rw [mul_one,← pow_succ,← e] at f
  have v := Nat.ModEq.add_right_cancel' 1 (f.trans b.symm)
  have c := Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 2 3 by decide).pow_left (g+1)) v
  have q := Nat.ModEq.cancel_left_of_coprime (Routing.pow32 19 (g+1)).symm
    (Nat.ModEq.add_right_cancel' m c)
  rw [pow_succ'] at q
  have a : i % 2^g = r % 2^g := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) q
  rw [Nat.mod_eq_of_lt l] at a
  exact ⟨i/2^g,by rw [← a,Nat.div_add_mod]⟩

/-- Exact classification, including the clock and endpoint of every loss. -/
theorem four_rows :
    Short 20 t x z ∧ Drop 20 x ↔
      Row 389087225 34 78968197 t x z ∨
      Row 8979021817 33 3644720795 t x z ∨
      Row 7975731193 32 6474939905 t x z ∨
      Row 12270698489 33 4980862153 t x z := by
  constructor
  · rintro ⟨p,b⟩
    have o := p.spec.2.1
    rcases (p.twenty_iff.mp b).forms with ⟨i,rfl⟩|⟨i,rfl⟩
    · obtain ⟨g,h,rfl,e⟩ := final_gap p (prefixA.shift i)
      rcases h with rfl|rfl
      · obtain ⟨j,rfl⟩ := index_form e o 1 (by decide) (by decide)
        exact .inr (.inl ⟨j,rfl,by ring,by omega⟩)
      obtain ⟨j,rfl⟩ := index_form e o 0 (by decide) (by decide)
      exact .inl ⟨j,rfl,by ring,by omega⟩
    obtain ⟨g,h,rfl,e⟩ := final_gap p (prefixB.shift i)
    rcases h with rfl|rfl
    · obtain ⟨j,rfl⟩ := index_form e o 1 (by decide) (by decide)
      exact .inr (.inr (.inl ⟨j,rfl,by ring,by omega⟩))
    obtain ⟨j,rfl⟩ := index_form e o 2 (by decide) (by decide)
    exact .inr (.inr (.inr ⟨j,rfl,by ring,by omega⟩))
  rintro (h|h|h|h)
  · exact h.loss (prefixA.last (g:=2) (.inr rfl) (by decide) (by decide)) (.inl (by decide))
  · exact h.loss twenty (.inl (by decide))
  · exact h.loss ((prefixB.shift 1).last (g:=1) (.inl rfl) (by decide) (by decide))
      (.inr (by decide))
  exact h.loss ((prefixB.shift 2).last (g:=2) (.inr rfl) (by decide) (by decide))
    (.inr (by decide))

end ConjectureLab.Collatz.Histories
