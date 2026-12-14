module

public import ConjectureLab.CollatzLeftEightyFour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sharp returns at arbitrarily large heights

A block of true halvings realizes each of the three labels.
The starting and ending words and the depth difference certify
the absence of interior contacts, without a scan of the block.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace CutPairs
open Finset

noncomputable section

open Choices Cuts

variable {A : ℕ → Prop} {X Z B Y F : ℕ → ℕ} {x y z w a b p q i j k H : ℕ}

variable {u : ℕ}

def seed (u : ℕ) := 27*(u+1)-1

def section84 (u a i : ℕ) := 2^(84-i)*(seed u*3^(a+1))

theorem seeds (f : Wide u) : 1225 ≤ seed u ∧ seed u/3^3=u ∧ 2^84*seed u/3^56=u := by
  rcases f with rfl|rfl|rfl <;> decide +kernel

theorem wide_label (f : Wide u) : ∃ i < 19, cell i%2=1 ∧ 2*cell (i+1)=u := by
  rcases f with rfl|rfl|rfl
  · exact ⟨0,by decide,by decide,by decide⟩
  · exact ⟨12,by decide,by decide,by decide⟩
  · exact ⟨15,by decide,by decide,by decide⟩

theorem section_step (lt : i < 84) (u a : ℕ) :
    section84 u a i = 2*section84 u a (i+1) := by
  unfold section84
  rw [show 84-i=84-(i+1)+1 by omega,pow_succ',mul_assoc]

theorem section_true (u a i : ℕ) (le : i ≤ 84) :
    orbit shortcut i (section84 u a 0) = section84 u a i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [shortcut_orbit_add,ih (by omega),section_step (by omega)]
    change shortcut (2*section84 u a (i+1)) = _
    simp [shortcut]

theorem section_large (f : Wide u) (a i : ℕ) :
    a < section84 u a i ∧ 1225 ≤ section84 u a i := by
  have h := (seeds f).1
  have e : a < 3^(a+1) := by
    exact (Nat.lt_succ_self a).trans (Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_left (by decide) _))
  have l := Nat.le_mul_of_pos_left (seed u*3^(a+1)) (Nat.two_pow_pos (84-i))
  exact ⟨e.trans_le ((Nat.le_mul_of_pos_left _ (by omega)).trans l),
    h.trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans l)⟩

theorem section_admissible (f : Wide u) (a : ℕ) :
    Admissible (section84 u a) 84 ∧ weight (section84 u a) 84=0 := by
  refine ⟨⟨fun i li => .inl (by rw [section_step li]; omega),
    fun i _ => safe19 (section_large f a (i+1)).2⟩,?_⟩
  apply sum_eq_zero
  intro i hi
  have := section_step (mem_range.mp hi) u a
  simp [rise,show section84 u a (i+1) = section84 u a i/2 by omega]

theorem section_codes (f : Wide u) (a : ℕ) :
    section84 u a 0/3^(a+1+56)=u ∧ section84 u a 84/3^(a+1+3)=u := by
  have e : section84 u a 0=3^(a+1)*(2^84*seed u) := by
    unfold section84
    rw [Nat.sub_zero]
    ring
  have d : section84 u a 84=3^(a+1)*seed u := by simp [section84,mul_comm]
  rw [e,pow_add 3 (a+1),Nat.mul_div_mul_left _ _ (by positivity),d,pow_add 3 (a+1),
    Nat.mul_div_mul_left _ _ (by positivity)]
  exact ⟨(seeds f).2.2,(seeds f).2.1⟩

theorem section_only (f : Wide u) (a : ℕ) :
    Signal (section84 u a 0) ∧ Signal (section84 u a 84) ∧ signals (section84 u a) 84=1 := by
  obtain ⟨i,li,odd,e⟩ := wide_label f
  obtain ⟨l,r⟩ := section_codes f a
  obtain ⟨g,wt⟩ := section_admissible f a
  have s : Tag cell 19 (section84 u a 0) i (a+1+56) := ⟨li,odd,l.trans e.symm⟩
  have t : Tag cell 19 (section84 u a 84) i (a+1+3) := ⟨li,odd,r.trans e.symm⟩
  exact ⟨signal_iff.mpr (tag_iff.mpr ⟨_,_,s⟩),signal_iff.mpr (tag_iff.mpr ⟨_,_,t⟩),
    (same_depth g s t).mp (by omega)⟩

theorem sharp (f : Wide u) (M : ℕ) :
    ∃ n a, (∀ i ≤ 84, M < orbit shortcut i n) ∧
      n/3^(a+53)=u ∧ orbit shortcut 84 n/3^a=u ∧ Signal n ∧ Signal (orbit shortcut 84 n) ∧
      ∀ i, 0 < i → i < 84 → ¬Signal (orbit shortcut i n) := by
  classical
  obtain ⟨l,r,one⟩ := section_only f M
  refine ⟨section84 u M 0,M+1+3,fun i hi => ?_,?_⟩
  · rw [section_true _ _ _ hi]
    exact (section_large f M i).1
  rw [section_true _ _ _ le_rfl]
  refine ⟨(section_codes f M).1,(section_codes f M).2,l,r,?_⟩
  intro i pi lt
  rw [section_true _ _ _ lt.le]
  obtain ⟨j,e⟩ := card_eq_one.mp one
  have uniq (k : ℕ) (lk : k < 84) (s : Signal (section84 u M k)) : k=j := by
    apply mem_singleton.mp
    rw [← e]
    exact mem_filter.mpr ⟨mem_range.mpr lk,s⟩
  exact fun s => pi.ne ((uniq _ (by decide) l).trans (uniq _ lt s).symm)

end
end CutPairs
end ConjectureLab.Collatz
