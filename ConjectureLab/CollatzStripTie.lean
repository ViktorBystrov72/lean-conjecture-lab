module

public import ConjectureLab.CollatzStripPrefixes
public import ConjectureLab.CollatzCoreFamilies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An exact exit recovers a genuine periodic point

If the restored comparison becomes an equality, the odd endpoint is
a positive lift of the departing state. Its shortcut orbit closes with
the prescribed labels, without dropping an odd binary digit.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace PrefixForest
open Finset

noncomputable section

open Choices Partners Savings Frontier Markers Separation Tally

variable {p u x y z k a b r s t : ℕ}

def Tie (p u x : ℕ) : Prop :=
  Sink p u x ∧ orbit grow u (shortcut x) = 2^p*shortcut x

theorem scaled_iterates (e : grow y = 2^a * grow x) (pos : 0 < u) :
    orbit grow u y = 2^a * orbit grow u x := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [orbit,e,grow_scale,orbit]

theorem Tie.compare (h : Tie p u x) (f : Read u x k y) :
    3*y+1 = 2^(p-k)*(3*x+1) := by
  have b := odd_formula h.1.odd f
  have e := b.1
  rw [h.2,mul_left_comm 2,odd_double h.1.odd,f.1] at e
  have a : 2^p = 2^k * 2^(p-k) := by
    rw [← pow_add,Nat.add_sub_of_le (h.1.member.shorter f).le]
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k)
  rw [← mul_assoc (2^k) (2^(p-k)),← a]
  nlinarith only [e]

theorem Tie.periodic (h : Tie p u x) (f : Read u x k y) : Path p u y y := by
  have e : grow y = 2^(p-k) * grow x := by
    rw [grow_odd (by have := f.2; omega : y%2=1),grow_odd h.1.odd]
    exact h.compare f
  have v := scaled_iterates e h.1.member.rises
  rw [f.1,← mul_assoc,← pow_add,Nat.sub_add_cancel (h.1.member.shorter f).le] at v
  exact path_to_odd (by have := f.2; omega) v f.2

theorem Tie.lift (h : Tie p u x) (f : Read u x k y) :
    ∃ j > 0, p-k=2*j ∧ y=liftOdd j x := by
  have e := h.compare f
  have ret : 2^(p-k) ≡ 1 [MOD 3^(0+1)] := by
    change 2^(p-k)%3 = 1%3
    rw [mul_add,mul_one,mul_left_comm] at e
    omega
  obtain ⟨j,hj⟩ := period_dvd ret
  change p-k = 2*j at hj
  have lt := h.1.member.shorter f
  refine ⟨j,by omega,hj,?_⟩
  rw [hj,pow_mul] at e
  have a := liftOdd_formula j x
  change 3*y+1 = 4^j*(3*x+1) at e
  omega

theorem Tie.at_five (h : Tie p u x) :
    ∃ y, y%8=5 ∧ Path p u y y := by
  obtain ⟨k,y,f⟩ := read_exists h.1.member.pos u
  obtain ⟨j,pos,_,e⟩ := h.lift f
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  refine ⟨y,?_,h.periodic f⟩
  rw [e,liftOdd]
  have := liftOdd_odd h.1.odd i
  omega

end
end PrefixForest
end ConjectureLab.Collatz
