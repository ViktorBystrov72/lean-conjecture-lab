module

public import ConjectureLab.CollatzMidpointTranslation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The exact interval at every fixed odd displacement

For a finite rank, the forward and backward primitive classes
give the upper and lower endpoints respectively. An empty interval
is allowed. For a full positive start the whole quadrant occurs.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Midpoints

noncomputable section

open Finset Filter Partners Savings Frontier

variable {a b c d e f g h i j k l m n p q r s t u v w x y z D B N : ℕ}

theorem back_exact (c : Same n (2^r*z)) (p : Primitive x) (b : Core x u k z) :
    Back n t u ↔ k ≤ t+r := by
  have a := c.scale t
  rw [← mul_assoc,← pow_add] at a
  constructor
  · rintro ⟨y,h⟩
    by_contra! bad
    obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le bad.le
    have q : Same (orbit grow u x) (2^j*orbit grow u y) := by
      have g := (h.trans a).symm.scale j
      rw [← mul_assoc,← pow_add,add_comm j,← e] at g
      exact b.eq.trans g
    rw [← grow_scale,same_iterate] at q
    exact p ((saves_iff.mpr ⟨_,q⟩).down (by omega))
  intro le
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le le
  have g := b.eq.scale j
  rw [← mul_assoc,← pow_add,add_comm j,← e] at g
  exact ⟨2^j*x,by rw [grow_scale]; exact g.trans a.symm⟩

theorem section_iff (c : Same n (2^r*z)) (p : Primitive x) (b : Core x u k z)
    (a : Rank (orbit grow u n) j) : Match n t u ↔ t ≤ j ∧ k ≤ t+r :=
  and_congr ⟨a.bound,fun l => a.1.down l⟩ (back_exact c p b)

theorem radius_iff (c : Same n (2^r*z)) (p : Primitive x) (b : Core x u k z)
    (a : Rank (orbit grow u n) j) : (∃ t, Match n t u) ↔ k ≤ j+r := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨l,v⟩ := (section_iff c p b a).mp h
    omega
  exact fun l => ⟨j,(section_iff c p b a).mpr ⟨le_rfl,l⟩⟩

theorem Match.bounds (m : Match n t u) (pn : 0 < n) (a : Rank n k) :
    u ≤ t+k ∧ t ≤ k+worst u+2 := by
  obtain ⟨j,_,l,b⟩ := a.forward pn u
  obtain ⟨y,e⟩ := m.2
  have c := (rank_same e.symm (rank_scale a t)).bound ((saves_zero y).push u)
  have v := b.bound m.1
  omega

theorem back_full (pn : 0 < n) (f : Full n) (t u : ℕ) : Back n t u := by
  obtain ⟨x,h⟩ := saves_iff.mp (f (worst u+2))
  obtain ⟨y,a,c⟩ := unit_lift (Nat.pos_of_mul_pos_left (h.pos pn))
  obtain ⟨v,q⟩ := worst_covers u y a
  rw [pow_add,mul_assoc] at h
  apply back_mono (t := 0) _ (by omega)
  refine ⟨v,?_⟩
  rw [pow_zero,one_mul,image_of_path q]
  exact (h.trans (c.scale _)).symm

theorem quadrant_iff (pn : 0 < n) :
    (∀ t u, Match n t u) ↔ Full n :=
  ⟨fun h t => zero_iff.mp (h t 0),fun f t u =>
    ⟨(full_iterate pn u).mpr f t,back_full pn f t u⟩⟩

end
end Midpoints
end ConjectureLab.Collatz
