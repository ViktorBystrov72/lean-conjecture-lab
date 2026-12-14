module

public import ConjectureLab.CollatzSlopePascal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The targets reached by a full binary block

The t-bit starts with d odd steps fill exactly the target residues
of cost at most t. The binary block may already have collisions.
With a cap on the affine contribution their multiplicity is bounded.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace SlopeLaw
open Finset

noncomputable section

open InverseMass Partners Savings Filter

variable {x y z n m i j t d k r b u p : ℕ}

def starts (d t : ℕ) := (range (2^t)).filter fun x => oddSteps t x = d

def units (d : ℕ) := (range (3^d)).filter fun y => ¬3 ∣ y

open Classical in
def hits (d t : ℕ) := (units d).filter fun y => cost d y ≤ t

theorem starts_count (d t : ℕ) : (starts d t).card = t.choose d :=
  Frontier.parity_classes t d

theorem ends (pos : 0 < d) (e : x ∈ starts d t) :
    orbit shortcut t x ∈ hits d t := by
  classical
  obtain ⟨l,h⟩ := mem_filter.mp e
  have b := shortcut_block_lt (show x < 2^t*1 by simpa using mem_range.mp l)
  rw [h,mul_one] at b
  have a : Path t d x (orbit shortcut t x) := ⟨rfl,h⟩
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr b,unit_target (pos.trans_eq h.symm)⟩,
    cost_le a⟩

theorem hit_image (pos : 0 < d) (t : ℕ) :
    hits d t = (starts d t).image (orbit shortcut t) := by
  classical
  ext y
  constructor
  · intro a
    obtain ⟨v,l⟩ := mem_filter.mp a
    obtain ⟨ey,u⟩ := mem_filter.mp v
    obtain ⟨x,p⟩ := cost_spec d u
    have r := p.pad (t-cost d y)
    rw [Nat.sub_add_cancel l] at r
    obtain ⟨h,b,_⟩ := shortcut_digit_split t (2^(t-cost d y)*x)
    rw [r.2] at h
    rw [r.1,r.2,Nat.mod_eq_of_lt (mem_range.mp ey)] at b
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),h⟩,b⟩
  · intro a
    obtain ⟨w,v,rfl⟩ := mem_image.mp a
    exact ends pos v

theorem hits_le (pos : 0 < d) (t : ℕ) : (hits d t).card ≤ t.choose d := by
  rw [hit_image pos,← starts_count]
  exact card_image_le

/-- Normalized affine contribution of a path. -/
def error (t x : ℕ) : ℝ := Partners.height t x - x

theorem error_nonneg (t x : ℕ) : 0 ≤ error t x := sub_nonneg.mpr (le_height _ _)

theorem same_end (a : x ∈ starts d t) (b : z ∈ starts d t)
    (e : orbit shortcut t x = orbit shortcut t z) :
    (x : ℝ)+error t x = z+error t z := by
  simp only [error,Partners.height,(mem_filter.mp a).2,(mem_filter.mp b).2,e]
  ring

open Classical in
def short (m d t : ℕ) := (starts d t).filter fun x => error t x < m

theorem short_bound (pos : 0 < d) (m t : ℕ) :
    (short m d t).card ≤ (hits d t).card*m := by
  classical
  have bound (x) (a : x ∈ short m d t) : 0 < m :=
    Nat.cast_pos (α := ℝ) |>.mp ((error_nonneg _ _).trans_lt (mem_filter.mp a).2)
  conv_rhs => rw [← card_range m,← card_product]
  apply card_le_card_of_injOn (fun x => (orbit shortcut t x,x%m))
  · intro x h
    exact mem_product.mpr ⟨ends pos (mem_filter.mp h).1,
      mem_range.mpr (Nat.mod_lt _ (bound _ h))⟩
  intro x hx z hz e
  obtain ⟨q,r⟩ := Prod.mk.inj e
  obtain ⟨a,h⟩ := mem_filter.mp hx
  obtain ⟨b,g⟩ := mem_filter.mp hz
  have f := same_end a b q
  have l : x < z+m := by
    exact_mod_cast (by linarith only [f,g,error_nonneg t x] : (x : ℝ)<z+m)
  have v : z < x+m := by
    exact_mod_cast (by linarith only [f,h,error_nonneg t z] : (z : ℝ)<x+m)
  have mod : x ≡ z [MOD m] := r
  exact mod.eq_of_abs_lt (abs_lt.mpr ⟨by omega,by omega⟩)

end
end SlopeLaw
end ConjectureLab.Collatz
