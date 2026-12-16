module

public import ConjectureLab.CollatzDigitCounts
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equal growth up to dilation for every residue pair
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Finset Partners
open scoped Classical
noncomputable section

variable {σ : Type*} {s : ℕ → σ} {c : σ} {b m K : ℕ}

theorem units_double (X : ℕ) : 2*(units X).card ≤ (units (16*X)).card := by
  have g : range 2 ×ˢ units X ⊆
      (units (16*X)).image (fun y => (oddSteps 4 y,orbit shortcut 4 y)) := by
    rintro ⟨d,z⟩ w
    obtain ⟨b,p⟩ := mem_product.mp w
    have h : d < 2 := mem_range.mp b
    obtain ⟨u,a⟩ := mem_units.mp p
    obtain ⟨_,l,v⟩ := mem_basin.mp u
    obtain ⟨S,g,f⟩ := inverse_tree (b:=0) (k:=4) (d:=d) a (by omega) (by omega)
    obtain ⟨y,e⟩ := card_pos.mp (g.symm ▸ Nat.two_pow_pos 0 : 0 < S.card)
    obtain ⟨q,o,i⟩ := f y e
    have r : y ≤ 16*X := calc
      y ≤ 3^oddSteps 4 y * y := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2^4 * orbit shortcut 4 y := (shortcut_envelope 4 y).1
      _ ≤ 16*X := by rw [o]; exact Nat.mul_le_mul_left _ l
    have t := reachesOne_of_shortcut_meeting (n:=y) (k:=4) (l:=0) o v
    exact mem_image.mpr ⟨y,mem_units.mpr ⟨mem_basin.mpr ⟨by omega,r,t⟩,q⟩,
      Prod.ext i o⟩
  simpa only [card_product,card_range] using (card_le_card g).trans card_image_le

theorem units_iter (n X : ℕ) : 2^n*(units X).card ≤ (units (16^n*X)).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact (Nat.mul_le_mul_left _ ih).trans (units_double _)

/-- All residue pairs have at least as many witnesses up to C X as there
are convergent positive integers up to X. The constant is simultaneous. -/
def Frequent (s : ℕ → σ) (c : σ) (m C : ℕ) : Prop :=
  ∀ r < m, ∀ u < m, ∀ X, (basin X).card ≤ (hits s c m r u (C*X)).card

theorem Universal.frequent (p : Universal s c m K) (h : 0 < K) :
    ∃ C > 0, Frequent s c m C := by
  let n := 2*(K+1)
  refine ⟨K*(16^n*5),by positivity,?_⟩
  intro r hr u hu X
  have g := p.count hr hu (16^n*(5*X))
  have b : 2*(K+1) ≤ 2^n := Nat.lt_two_pow_self.le
  apply Nat.le_of_mul_le_mul_left _ (show 0 < K+1 by omega)
  calc
    (K+1)*(basin X).card ≤ (K+1)*(2*(units (5*X)).card) :=
      Nat.mul_le_mul_left _ (basin_bound X)
    _ = 2*(K+1)*(units (5*X)).card := by ring
    _ ≤ 2^n*(units (5*X)).card := Nat.mul_le_mul_right _ b
    _ ≤ (units (16^n*(5*X))).card := units_iter n _
    _ ≤ _ := by simpa only [mul_assoc] using g

theorem Reader.frequent [Finite σ] (p : Reader b s) (h : 1 < b) :
    ∃ c : σ, ∀ m > 0, ∃ C > 0, Frequent s c m C := by
  obtain ⟨c,f⟩ := p.universal h
  refine ⟨c,fun m hm => ?_⟩
  obtain ⟨_,e,g⟩ := f m hm
  exact g.frequent e

end
end ConjectureLab.Collatz.Digit
