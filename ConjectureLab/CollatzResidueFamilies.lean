module

public import ConjectureLab.CollatzResidueDichotomy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Many occurrences of every prescribed low block

Separate an initial cover from an inverse tree. The two pieces
have a fixed total odd count for every low residue, even if the
residue changes the count in the first few steps. Applying the
construction at a saved image keeps a common high quotient.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Positions
open Finset

noncomputable section

open Partners Frontier Savings

variable {r c q b j t k v n d X : ℕ}

/-- The same time and count work for every permitted low block.
The 2^b different starts already differ by the end of the cover. -/
theorem many_paths (u : ¬3 ∣ v) (hc : c < 2^r) (l : oddSteps r c ≤ q)
    (hj : 0 < j) (p : Cover q j t) (room : r+t+4*q+6*b ≤ k) :
    ∃ S : Finset ℕ, S.card = 2^b ∧ ∀ y ∈ S, Path k (q+j+b) y v ∧ y%2^r=c := by
  let a := oddSteps r c
  obtain ⟨B,size,h⟩ := inverse_tree (k := k-(r+t)) (d := q-a+b) (b := b)
    u (by omega) (by omega)
  have pick (x : ℕ) (hx : x ∈ B) :=
    (binary_iff hj hc).mp (p.relax l) x (h x hx).1
  choose! f path low using pick
  have inj : Set.InjOn f ↑B := by
    intro x hx z hz e
    exact (path x hx).1.symm.trans
      ((congrArg (orbit shortcut (r+t)) e).trans (path z hz).1)
  refine ⟨B.image f,(card_image_of_injOn inj).trans size,?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have g := (path x hx).join (h x hx).2
  rw [Nat.add_sub_of_le (by omega : r+t ≤ k),
    show oddSteps r c+j+(q-a+b)=q+j+b by unfold a; omega] at g
  exact ⟨g,low x hx⟩

/-- All witnesses in one binary interval with high part X, at
one fixed depth d. Only the lower r digits are prescribed. -/
def Family (n d k X r q b : ℕ) : Prop :=
  ∀ c < 2^r, oddSteps r c ≤ q → ∃ S : Finset ℕ, S.card = 2^b ∧
    ∀ y ∈ S, orbit grow d y = orbit grow d n ∧ y/2^k=X ∧ y%2^r=c

theorem Family.saving (f : Family n d k X r q b) : Can d r n := by
  obtain ⟨S,e,h⟩ := f 0 (Nat.two_pow_pos _)
    (by simpa using (halves r 0).2.le.trans (Nat.zero_le q))
  obtain ⟨y,hy⟩ := card_pos.mp (e.symm ▸ Nat.two_pow_pos b)
  obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero (h y hy).2.2
  exact ⟨m,by rw [← (h _ hy).1,grow_scale]⟩

theorem Family.nonempty (f : Family n d k X r q b) :
    ∃ y, orbit grow d y = orbit grow d n ∧ y/2^k=X := by
  obtain ⟨S,e,h⟩ := f 0 (Nat.two_pow_pos _)
    (by simpa using (halves r 0).2.le.trans (Nat.zero_le q))
  obtain ⟨y,hy⟩ := card_pos.mp (e.symm ▸ Nat.two_pow_pos b)
  exact ⟨_,(h y hy).1,(h y hy).2.1⟩

/-- If z is a witness of the saving, the common high part is at
least z. The construction changes only the first q+j+b odd inputs. -/
theorem family_of_witness {z : ℕ} (pn : 0 < n)
    (w : orbit grow d n = 2^k*orbit grow d z)
    (hj : 0 < j) (p : Cover q j t) (room : r+t+4*q+6*b ≤ k)
    (early : q+j+b ≤ d) :
    ∃ X ≥ z, Family n d k X r q b := by
  let i := q+j+b
  let v := orbit grow i z
  have u : ¬3 ∣ v := unit_at (source_pos pn w) (by unfold i; omega)
  refine ⟨v/3^i,?_,fun c hc l => ?_⟩
  · rw [ge_iff_le,Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),mul_comm]
    exact grow_lower z i
  obtain ⟨S,e,g⟩ := many_paths u hc l hj p room
  refine ⟨S,e,fun y hy => ?_⟩
  obtain ⟨a,f⟩ := g y hy
  have H := (shortcut_digit_split k y).2.2
  rw [a.1,a.2] at H
  refine ⟨?_,H,f⟩
  have im : orbit grow i y = orbit grow i (2^k*z) := by
    rw [grow_scale]
    exact image_of_path a
  obtain ⟨m,h⟩ := Nat.exists_eq_add_of_le early
  rw [w,← grow_scale,h,grow_add,grow_add _ _ (2^k*z),im]


/-- An error estimate for the left end of this entire interval.
The constant does not depend on any of the parameters. -/
theorem family_near :
    ∃ K : ℕ, ∀ {n d k r q b j t : ℕ}, 0 < n → Can d k n →
      0 < j → Cover q j t → r+t+4*q+6*b ≤ k → q+j+b ≤ d →
      ∃ X, Family n d k X r q b ∧ 3^d*(2^k*X) ≤ orbit grow d n ∧
        orbit grow d n ≤ 3^d*(2^k*X) + K*2^(k+Routing.clock d) := by
  obtain ⟨K,h⟩ := Routing.preimage_rate
  refine ⟨K,?_⟩
  rintro n d k r q b j t pn ⟨z,w⟩ hj p room early
  obtain ⟨X,le,f⟩ := family_of_witness (z := rightmost d z) pn
    (by rw [rightmost_eq,w]) hj p room early
  obtain ⟨y,e,g⟩ := f.nonempty
  have l : 2^k*X ≤ y := by rw [← g]; exact Nat.mul_div_le _ _
  refine ⟨_,f,?_,?_⟩
  · rw [← e]
    exact (Nat.mul_le_mul_left _ l).trans (grow_lower _ _)
  · rw [w,pow_add]
    have lo := Nat.mul_le_mul_left (3^d) (Nat.mul_le_mul_left (2^k) le)
    linarith only [lo,Nat.mul_le_mul_left (2^k) (h z (source_pos pn w) d)]

/-- Every full class contains the entire table of residues with
any prescribed multiplicity in a single interval. -/
theorem full_iff_families (pn : 0 < n) :
    Full n ↔ ∀ r b : ℕ, ∃ d k X, Family n d k X r r b := by
  constructor
  · intro g r b
    obtain ⟨d,w⟩ := g (r+period r+4*r+6*b)
    obtain ⟨z,h⟩ := w.later (show d ≤ d+r+1+b by omega)
    obtain ⟨X,_,f⟩ := family_of_witness pn h (by decide : 0 < 1)
      ((one_iff r _).mpr le_rfl) le_rfl (by omega)
    exact ⟨_,_,_,f⟩
  · intro g r
    obtain ⟨d,k,X,f⟩ := g r 0
    exact ⟨d,f.saving⟩



/-- The width is independent of the requested lower bound B and
the member n of a full class. Only the position and meeting depth
are chosen after B. -/
theorem high_families (pn : 0 < n) (g : Full n)
    (hj : 0 < j) (p : Cover q j t) (room : r+t+4*q+6*b ≤ k) (B : ℕ) :
    ∃ d X, B ≤ X ∧ Family n d k X r q b := by
  obtain ⟨d,w⟩ := g (k+B)
  obtain ⟨z,e⟩ := w.later (show d ≤ d+q+j+b by omega)
  have l : B ≤ 2^B*z := Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ (source_pos pn e))
  have f : orbit grow (d+q+j+b) n = 2^k*orbit grow (d+q+j+b) (2^B*z) := by
    rw [grow_scale,← mul_assoc,← pow_add,e]
  obtain ⟨X,le,h⟩ := family_of_witness pn f hj p room (by omega)
  exact ⟨_,_,l.trans le,h⟩


end
end Positions
end ConjectureLab.Collatz
