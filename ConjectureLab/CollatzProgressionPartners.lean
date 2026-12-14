module

public import ConjectureLab.CollatzProgressionClock
public import ConjectureLab.CollatzSavingTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Many members of each progression inside one binary interval

Replace an initial dilation by partners in arbitrary residue
classes. At fixed depth all chosen members share the same
high quotient. The odd count being positive makes them strictly
larger than the initial dilated start.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {M d j t s k b v n y z X : ℕ}

theorem Routes.many (q : Routes M j s) (u : ¬3 ∣ v) (room : s+6*b ≤ k) (c : ℕ) :
    ∃ S : Finset ℕ, S.card=2^b ∧ ∀ y ∈ S, Path k (j+b) y v ∧ y ≡ c [MOD M] := by
  obtain ⟨B,size,h⟩ := inverse_tree (k := k-s) (d := b) (b := b) u le_rfl (by omega)
  have pick (x : ℕ) (hx : x ∈ B) := q x (h x hx).1 c
  choose! f path low using pick
  have inj : Set.InjOn f ↑B := by
    intro x hx z hz e
    exact (path x hx).1.symm.trans ((congrArg (orbit shortcut s) e).trans (path z hz).1)
  refine ⟨B.image f,(card_image_of_injOn inj).trans size,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have g := (path x hx).join (h x hx).2
  rw [Nat.add_sub_of_le (by omega : s ≤ k)] at g
  exact ⟨g,low x hx⟩

theorem interior (a : Path k j y v) (p : 0<j) : 2^k*(y/2^k) < y := by
  have le := Nat.mul_div_le y (2^k)
  by_contra! l
  have f := a.2
  have q := (halves k (y/2^k)).2
  rw [le.antisymm l,f] at q
  omega

def Box (M n d k X b : ℕ) : Prop :=
  ∀ c, ∃ S : Finset ℕ, S.card=2^b ∧ ∀ y ∈ S,
    y ≡ c [MOD M] ∧ y/2^k=X ∧ 2^k*X < y ∧ orbit grow d y = orbit grow d n

theorem Box.construct (pn : 0<n) (w : orbit grow d n = 2^k*orbit grow d z)
    (q : Routes M j s) (p : 0<j) (l : j+b ≤ d) (r : s+6*b ≤ k) :
    ∃ X ≥ z, Box M n d k X b := by
  let i := j+b
  let v := orbit grow i z
  have u : ¬3 ∣ v := unit_at (source_pos pn w) (by unfold i; omega)
  refine ⟨v/3^i,?_,fun c => ?_⟩
  · rw [ge_iff_le,Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),mul_comm]
    exact grow_lower z i
  obtain ⟨S,e,g⟩ := q.many u r c
  refine ⟨S,e,fun y hy => ?_⟩
  obtain ⟨a,f⟩ := g y hy
  have H := (shortcut_digit_split k y).2.2
  rw [a.1,a.2] at H
  have inside := interior a (by omega)
  rw [H] at inside
  refine ⟨f,H,inside,?_⟩
  have im : orbit grow i y = orbit grow i (2^k*z) := by
    rw [grow_scale]
    exact image_of_path a
  obtain ⟨m,h⟩ := Nat.exists_eq_add_of_le l
  rw [w,← grow_scale,h,grow_add,grow_add _ _ (2^k*z),im]

theorem box (pn : 0<n) (pm : 0<M) (w : orbit grow d n = 2^k*orbit grow d z)
    (l : depth M+b ≤ d) (r : allowance M+6*b ≤ k) :
    ∃ X ≥ z, Box M n d k X b := by
  obtain ⟨j,s,p,h,g,q⟩ := schedule pm
  exact Box.construct pn w q p (by omega) (by omega)

theorem box_after_one (pn : 0<n) (reach : ReachesOne step n) :
    ∃ A : ℕ, ∀ M d k b : ℕ, 0<M → depth M+b ≤ d → allowance M+6*b ≤ k →
      A+210*k ≤ d → ∃ X, Box M n d k X b := by
  obtain ⟨A,_,f⟩ := after_one pn reach
  refine ⟨A,fun M d k b pm l r h => ?_⟩
  obtain ⟨z,w⟩ := f d k h
  obtain ⟨X,_,g⟩ := box pn pm w l r
  exact ⟨X,g⟩

end
end Progressions
end ConjectureLab.Collatz
