module

public import ConjectureLab.CollatzLeftUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Required meetings on the ternary boundary

A marked leaf equals the entire word 2w. The meeting it records
is an even halving on one side and an odd rounding on the other.
Every boundary circuit meets every left endpoint cycle in this way.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

theorem contact_leaf (h : Region A) (f : Leaf A x) (g : Lower A z b w) :
    Contact x z w ↔ z%2=1 ∧ x=2*w := by
  constructor
  · rintro ⟨odd,a,e⟩
    rcases Nat.eq_zero_or_pos a with rfl|pos
    · exact ⟨odd,by simpa using e⟩
    · apply False.elim
      apply f.excludes h pos
      apply h.binary
      rw [e,show 2*w/2=w by omega]
      exact g.dst.1
  · rintro ⟨odd,eq⟩
    exact ⟨odd,0,by simpa using eq⟩

theorem meet_iff (h : Region A) (f : Leaf A x) (xy : Allowed x y) (g : Lower A z b w) :
    Contact x z w ↔ x%2=0 ∧ z%2=1 ∧ y=w := by
  rw [contact_leaf h f g]
  rcases xy with e|⟨odd,_⟩ <;> omega

theorem meet_exact (h : Region A) (f : Leaf A x) (g : Lower A z b w)
    (ok : Contact x z w) : x+1 = 3^b*z := by
  obtain ⟨o,e⟩ := (contact_leaf h f g).mp ok
  rw [g.rounding,o,e]

theorem strict_rate (c : LowerCycle A Z B q) (h : Region A) (up : Circuit X p) :
    q*weight X p < p*levels B q := by
  have path := along (A := fun _ => True) (Y := X) (fun _ => trivial) up.edge p
  rw [up.loop] at path
  have lo : 3^weight X p < 2^p := by simpa using path.strict up.long
  have a := Nat.pow_lt_pow_left lo c.long.ne'
  have b := Nat.pow_lt_pow_left (c.over h) up.long.ne'
  rw [← pow_mul,← pow_mul,mul_comm (weight X p)] at a
  rw [← pow_mul,← pow_mul,mul_comm q,mul_comm (levels B q)] at b
  by_contra! le
  exact not_lt_of_ge (Nat.pow_le_pow_right (by decide : 0 < 3) le) (a.trans b)

theorem meet_count (c : LowerCycle A Z B q) (h : Region A) (up : Circuit X p)
    (s : ∀ i, A (X i)) :
    p*levels B q = q*weight X p + (positions Z q X p).card := by
  rw [← c.size h]
  exact c.determinant h (fun i _ => up.edge i) (fun i _ => .inl (s _)) up.loop

theorem must_contact (c : LowerCycle A Z B q) (h : Region A) (up : Circuit X p)
    (s : ∀ i, A (X i)) :
    ∃ i < p, ∃ j < q, Contact (X i) (Z j) (Z (j+1)) := by
  have lt := strict_rate c h up
  have eq := meet_count c h up s
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < (positions Z q X p).card)
  exact ⟨i,mem_positions.mp hi⟩

theorem meet (c : LowerCycle A Z B q) (h : Region A) (up : Rim A X p) :
    ∃ i < p, ∃ j < q, X i%2=0 ∧ Z j%2=1 ∧ X (i+1)=Z (j+1) ∧ X i+1=3^B j*Z j := by
  obtain ⟨i,hi,j,hj,ok⟩ := must_contact c h up.toCircuit up.alive
  obtain ⟨ev,odd,eq⟩ := (meet_iff h (up.inside i) (up.edge i) (c.edge j)).mp ok
  exact ⟨i,hi,j,hj,ev,odd,eq,meet_exact h (up.inside i) (c.edge j) ok⟩

end
end CutPairs
end ConjectureLab.Collatz
