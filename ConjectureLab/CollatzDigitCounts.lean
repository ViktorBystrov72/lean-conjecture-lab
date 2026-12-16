module

public import ConjectureLab.CollatzDigitLabels
public import ConjectureLab.CollatzDyadicMinOptimal
import Mathlib.Tactic.Positivity

/-!
# Comparing counts with the entire basin of one

Replacing an odd part a by 4a+1 injects the multiples of three in the
basin into the units in the same basin at a bounded cost in size.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Finset Partners
open scoped Classical
noncomputable section

variable {σ : Type*} {s : ℕ → σ} {c : σ}
variable {m K x y z b t d i j r u X : ℕ}

def basin (X : ℕ) : Finset ℕ := (Icc 1 X).filter (ReachesOne step)

def units (X : ℕ) : Finset ℕ := (basin X).filter fun x => ¬3 ∣ x

def hits (s : ℕ → σ) (c : σ) (m r u X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun x => s x = c ∧ Label m r u x

theorem mem_basin : x ∈ basin X ↔ 0 < x ∧ x ≤ X ∧ ReachesOne step x := by
  simp only [basin,mem_filter,mem_Icc,and_assoc,Nat.succ_le_iff]

theorem mem_units : x ∈ units X ↔ x ∈ basin X ∧ ¬3 ∣ x := mem_filter

theorem mem_hits :
    x ∈ hits s c m r u X ↔ 0 < x ∧ x ≤ X ∧ s x = c ∧ Label m r u x := by
  simp only [hits,mem_filter,mem_Icc,and_assoc,Nat.succ_le_iff]

/-- This relation is injective even before restricting to the basin. -/
def Lift (x y : ℕ) : Prop :=
  ∃ j a : ℕ, ¬2 ∣ a ∧ x = 2^j*a ∧ y = 2^j*(4*a+1)

theorem lift_unique (p : Lift x z) (q : Lift y z) : x = y := by
  obtain ⟨i,a,_,rfl,rfl⟩ := p
  obtain ⟨j,b,_,rfl,h⟩ := q
  obtain ⟨rfl,e⟩ := DyadicMin.odd_pow_unique (by omega) (by omega) h
  rw [show a = b by omega]

theorem lift_exists (p : x ∈ basin X) (d : 3 ∣ x) :
    ∃ y ∈ units (5*X), Lift x y := by
  obtain ⟨l,b,q⟩ := mem_basin.mp p
  obtain ⟨j,a,e,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd l.ne' 2 (by decide)
  have f : ¬3 ∣ 2^j := fun h =>
    (show ¬3 ∣ 2 by decide) (Nat.prime_three.dvd_of_dvd_pow h)
  have g : 3 ∣ a := ((Nat.prime_three.dvd_mul).mp d).resolve_left f
  have h : ¬3 ∣ 2^j*(4*a+1) := fun u =>
    ((Nat.prime_three.dvd_mul).mp u).elim f (by omega)
  have s₁ : orbit shortcut 3 (4*a+1) = orbit shortcut 1 a := by
    have o : (4*a+1)%2 ≠ 0 := by omega
    have v : a%2 ≠ 0 := by omega
    have w : shortcut (4*a+1) = 2^2*shortcut a := by
      simp only [shortcut,ite_eq_right o,ite_eq_right v,show 2^2=4 by rfl]
      omega
    rw [show 3 = 1+2 by rfl,shortcut_orbit_add]
    change orbit shortcut 2 (shortcut (4*a+1)) = shortcut a
    rw [w,(halves 2 _).1]
  have s₂ : orbit shortcut (j+3) (2^j*(4*a+1)) = orbit shortcut (j+1) (2^j*a) := by
    rw [shortcut_orbit_add,shortcut_orbit_add,(halves j _).1,(halves j _).1,s₁]
  refine ⟨_,mem_units.mpr ⟨mem_basin.mpr ⟨by positivity,?_,
    reachesOne_of_shortcut_meeting s₂ q⟩,h⟩,j,a,e,rfl,rfl⟩
  calc
    2^j*(4*a+1) ≤ 2^j*(5*a) := Nat.mul_le_mul_left _ (by omega)
    _ = 5*(2^j*a) := Nat.mul_left_comm _ _ _
    _ ≤ 5*X := Nat.mul_le_mul_left _ b

theorem basin_bound (X : ℕ) : (basin X).card ≤ 2*(units (5*X)).card := by
  let M := (basin X).filter fun x => 3 ∣ x
  have h (x : ℕ) (p : x ∈ M) : ∃ y ∈ units (5*X), Lift x y :=
    lift_exists (mem_filter.mp p).1 (mem_filter.mp p).2
  choose! f hf e using h
  have g : M.card ≤ (units (5*X)).card :=
    card_le_card_of_injOn f hf (by
      intro x hx y hy eq
      apply lift_unique (e x hx)
      rw [eq]
      exact e y hy)
  have u : basin X ⊆ M ∪ units (5*X) := by
    intro x p
    by_cases d : 3 ∣ x
    · exact mem_union_left _ (mem_filter.mpr ⟨p,d⟩)
    obtain ⟨l,b,q⟩ := mem_basin.mp p
    exact mem_union_right _ (mem_units.mpr ⟨mem_basin.mpr ⟨l,by omega,q⟩,d⟩)
  have := (card_le_card u).trans (card_union_le _ _)
  omega

theorem Universal.count (p : Universal s c m K) (hr : r < m) (hu : u < m) (X : ℕ) :
    (units X).card ≤ (K+1)*(hits s c m r u (K*X)).card := by
  let A := range (K+1) ×ˢ hits s c m r u (K*X)
  have g : units X ⊆ A.image (fun v => orbit step v.1 v.2) := by
    intro z h
    obtain ⟨q,a⟩ := mem_units.mp h
    obtain ⟨l,b,w⟩ := mem_basin.mp q
    obtain ⟨y,f,k,o,j,i,v,e⟩ := p.transfer a w hr hu
    exact mem_image.mpr ⟨(i,y),mem_product.mpr ⟨mem_range.mpr (by omega),
      mem_hits.mpr ⟨by omega,k.trans (Nat.mul_le_mul_left _ b),o,j⟩⟩,e⟩
  have d := (card_le_card g).trans card_image_le
  simpa only [A,card_product,card_range] using d

end
end ConjectureLab.Collatz.Digit
