module

public import ConjectureLab.CollatzProgressionPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Joining two inverse constructions at a prescribed precision

A prefix with j odd inputs has a fixed residue modulo A and
can vary in every lift of this residue modulo A times 3^n.
A following word first handles precision 3^d A. Then the prefix
handles the remaining digits without changing the low part.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M A B m d j s t n v b x y : ℕ}

def Sweep (A B j s : ℕ) : Prop :=
  ∃ b, ∀ v, b ≡ v [MOD A] → ∃ x, Pattern s j x ∧ x ≡ v [MOD B]

theorem Sweep.later (q : Sweep A B j s) (l : s ≤ t) : Sweep A B j t := by
  obtain ⟨b,f⟩ := q
  refine ⟨b,fun v e => ?_⟩
  obtain ⟨x,h,r⟩ := f v e
  exact ⟨x,h.later l,r⟩

theorem Sweep.weaker (q : Sweep A B j s) (l : M ∣ B) : Sweep A M j s := by
  obtain ⟨b,f⟩ := q
  refine ⟨b,fun v e => ?_⟩
  obtain ⟨x,h,r⟩ := f v e
  exact ⟨x,h,r.of_dvd l⟩

theorem Sweep.finish (q : Sweep A (A*3^n) j s) (d t : ℕ) :
    ∃ b, ∀ y v, Pattern t d y → 3^d*b+2^s*y ≡ v [MOD A*3^d] →
      ∃ w, Pattern (s+t) (j+d) w ∧ w ≡ v [MOD A*3^n*3^d] := by
  obtain ⟨b,f⟩ := q
  refine ⟨b,fun y v g e => ?_⟩
  obtain ⟨i,_,r⟩ := Positions.shift e n
  obtain ⟨x,p,k⟩ := f (b+A*i) (Nat.add_mul_mod_self_left _ _ _).symm
  refine ⟨_,Patches.append p g,?_⟩
  have a := (k.mul_left' (3^d)).add_right (2^s*y)
  rw [mul_comm (A*3^n)]
  apply a.trans
  convert r using 1 <;> ring

theorem Sweep.join (q : Sweep A (A*3^n) j s) (f : Sweep M (A*3^d) d t)
    (odd : ¬2 ∣ A) (l : M ∣ A*3^d) :
    Sweep M (A*3^n*3^d) (j+d) (s+t) := by
  obtain ⟨b,g⟩ := q.finish d t
  obtain ⟨w,h⟩ := f
  refine ⟨3^d*b+2^s*w,fun v e => ?_⟩
  have c : (A*3^d).Coprime (2^s) := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm.pow_right _,Routing.pow32 _ _⟩
  have p : 0<A := by omega
  obtain ⟨x,_,r⟩ := solve (by positivity) c (3^d*b) v
  have a := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (e.trans (r.of_dvd l).symm)
  obtain ⟨y,t,z⟩ := h x (Nat.ModEq.cancel_left_of_coprime (c.of_dvd_left l) a)
  exact g y v t (((z.mul_left _).add_left _).trans r)

theorem Sweep.spans (q : Sweep A (A*3^n) j s) (f : Spans A d t)
    (odd : ¬2 ∣ A) (hd : 0<d) :
    ∀ v, ¬3 ∣ v → ∃ w, Pattern (s+t) (j+d) w ∧ w ≡ v [MOD A*3^n*3^d] := by
  intro v u
  obtain ⟨b,g⟩ := q.finish d t
  have c : (A*3^d).Coprime (2^s) := Nat.coprime_mul_iff_left.mpr
    ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm.pow_right _,Routing.pow32 _ _⟩
  have p : 0<A := by omega
  obtain ⟨x,_,r⟩ := solve (by positivity) c (3^d*b) v
  have a := dvd_pow_self 3 hd.ne'
  have k : ¬3 ∣ x := fun h => u ((r.dvd_iff (dvd_mul_of_dvd_right a A)).mp
    (dvd_add (dvd_mul_of_dvd_left a _) (dvd_mul_of_dvd_right h _)))
  obtain ⟨y,t,z⟩ := f x k
  exact g y v t (((z.mul_left _).add_left _).trans r)

theorem Sweep.attach (q : Sweep A B j s) (f : Spans A d t)
    (odd : ¬2 ∣ A) (hd : 0<d) (eq : B=A*3^n) (l : m*3^j ∣ B) :
    Spans m (j+d) (s+t) := by
  subst B
  intro v u
  obtain ⟨w,g,e⟩ := q.spans f odd hd v u
  rw [pow_add,← mul_assoc]
  exact ⟨w,g,e.of_dvd (mul_dvd_mul_right l _)⟩

end
end Progressions
end ConjectureLab.Collatz
