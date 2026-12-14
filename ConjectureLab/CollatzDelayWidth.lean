module

public import ConjectureLab.CollatzDelaySeeds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fitting every binary width while keeping the same displacement

Changing the tail by y ↦ 4y+1 shifts both its band and its shortcut
time by two. Two such changes suffice to get an odd predecessor
with the required number of initial divisions by two.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

def Fits (k s i h : ℕ) : Prop :=
  ∃ y b g, 5 ≤ y ∧ Band b y ∧ Clock y (b+h) (i+1) ∧
    b+g = k ∧ s ≤ g ∧ (2^g*y)%3 = 1

theorem options (m : ¬3 ∣ y) (r : ℕ) :
    (2^(r+4)*y)%3 = 1 ∨ (2^(r+2)*(4*y+1))%3 = 1 ∨
      (2^r*(4*(4*y+1)+1))%3 = 1 := by
  have e : ¬3 ∣ 2^r := by
    intro a
    exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow a)
  have v : 2^r%3=1 ∨ 2^r%3=2 := by omega
  rw [pow_add,pow_add]
  rw [Nat.mul_mod _ y, Nat.mul_mod _ (4*y+1), Nat.mul_mod _ (4*(4*y+1)+1),
    Nat.mul_mod (2^r) (2^4), Nat.mul_mod (2^r) (2^2)]
  rcases v with p|p <;> rw [p] <;> norm_num <;> omega

theorem fit_band (p : 5 ≤ y) (o : y%2 = 1) (m : ¬3 ∣ y) (f : Band b y)
    (c : Clock y (b+h) (i+1)) (l : s+b+4 ≤ k) : Fits k s i h := by
  let r := k-(b+4)
  have a : b+4+r = k := Nat.add_sub_of_le (by omega)
  rcases options m r with q|q|q
  · exact ⟨y,b,r+4,p,f,c,by omega,by omega,q⟩
  · refine ⟨4*y+1,b+2,r+2,by omega,f.raise,?_,by omega,by omega,q⟩
    rw [show b+2+h=b+h+2 by omega]
    exact c.raise (by omega) o
  refine ⟨4*(4*y+1)+1,b+2+2,r,by omega,f.raise.raise,?_,by omega,by omega,q⟩
  rw [show b+2+2+h=b+h+2+2 by omega]
  exact (c.raise (by omega) o).raise (by omega) (by omega)

theorem fit (w : Seed i h) (l : s+3*i+4 ≤ k) : Fits k s i h := by
  obtain ⟨y,b,p,o,m,f,u,c⟩ := w
  exact fit_band p o m f c (by omega)

/-- One parity word shared by all the constructed starts. -/
structure Cell (k s x : ℕ) : Prop where
  low : 2^k ≤ x
  high : x < 2^(k+1)
  digits : 2^s ∣ 3*x+1

theorem Fits.place (w : Fits k s i h) (ps : 0 < s) :
    ∃ x, Cell k s x ∧ Clock x (k+h) (i+2) := by
  obtain ⟨y,b,g,p,⟨l,u⟩,c,e,a,m⟩ := w
  let x := 2^g*y/3
  have d : 3*x+1 = 2^g*y := by unfold x; omega
  have q := Nat.mul_le_mul_left (2^g) l
  have v := Nat.mul_lt_mul_of_pos_left u (Nat.two_pow_pos g)
  rw [← d,mul_left_comm,← pow_add,add_comm g,e] at q
  rw [← d,mul_left_comm,← pow_add,show g+(b+1)=k+1 by omega] at v
  have z : 2 ≤ 2^k := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
  have r : 2 ∣ 3*x+1 := by
    rw [d]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (show g ≠ 0 by omega)) _
  refine ⟨x,⟨by omega,by omega,?_⟩,?_⟩
  · rw [d]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ a) _
  rw [show k+h=g+(b+h) by omega]
  exact c.prepend (by omega) (by omega) d

end
end Delays
end ConjectureLab.Collatz
