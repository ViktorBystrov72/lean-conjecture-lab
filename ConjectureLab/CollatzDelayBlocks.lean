module

public import ConjectureLab.CollatzDelaySeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Building a long chain in blocks of uniformly bounded price
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Delays

noncomputable section

open Finset Filter Partners Savings OddMass InverseMass Fusion Real

variable {x y z n j k t i d b a r s u v p q h m L M B D N H f g : ℕ}
variable {c ε δ : ℝ} {S R : Finset ℕ}

open Routing

theorem Route.edge (r : Route k s i y b h) (c : Bool)
    (l : s+b+gap c y+4 ≤ k) :
    ∃ a v, Route k s (i+1) (child c y) a v ∧ a+v=b+h+gap c y ∧ a ≤ b+gap c y := by
  have e := exact_gap r.unit c
  have u := rule c y
  have z := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) u.1
  have q := Nat.mul_le_mul z r.pos
  rw [← e] at q
  have o := child_odd c y
  have m := child_unit c y
  have p : 5 ≤ child c y := by omega
  obtain ⟨a,f⟩ := band_exists (show 3 ≤ child c y by omega)
  have bnd := r.band.change f e
  let v := b+h+gap c y-a
  have w : a+v=b+h+gap c y := Nat.add_sub_of_le (by omega)
  have cl : Clock (child c y) (a+v) (i+1+1) := by
    rw [w,add_comm (b+h)]
    exact r.first.prepend (by omega) o e
  exact ⟨a,v,⟨p,o,m,f,cl,r.history.more (fit_band p o m f cl (by omega))
    (detour f cl) (by omega) (by omega)⟩,w,by omega⟩

theorem Route.word (r : Route k s i y b h) (w : Word n)
    (l : s+b+price w y+4 ≤ k) :
    ∃ a v, Route k s (i+n) (endpt w y) a v ∧ a+v=b+h+price w y ∧ a ≤ b+price w y := by
  induction n with
  | zero => exact ⟨b,h,r,rfl,le_rfl⟩
  | succ n ih =>
    rw [price] at l ⊢
    rw [endpt]
    obtain ⟨d,q,g,t,u⟩ := ih (Fin.tail w) (by omega)
    obtain ⟨j,v,F,U,H⟩ := g.edge (w 0) (by omega)
    exact ⟨j,v,F,by omega,by omega⟩

theorem Route.width (r : Route k s i y b h)
    (u : 210*(b+h) ≤ 419*i+840) : 11130*b ≤ 4567*i+9240 := by
  have := detour r.band r.first
  omega

theorem blocks (c : ∀ x, ∃ w : Word B, 210*price w x ≤ 419*B)
    (l : 11130*(s+2*B+5)+4567*(N*B) ≤ 11130*k) :
    ∃ y b h, Route k s (N*B) y b h ∧ 210*(b+h) ≤ 419*(N*B)+840 := by
  induction N with
  | zero =>
    rw [zero_mul]
    exact ⟨5,0,4,start (by omega),by decide⟩
  | succ n ih =>
    rw [Nat.succ_mul n B] at l ⊢
    obtain ⟨y,b,h,r,u⟩ := ih (by omega)
    obtain ⟨w,a⟩ := c y
    have z := r.width u
    obtain ⟨d,v,f,e,_⟩ := r.word w (by omega)
    exact ⟨_,d,v,f,by omega⟩

theorem Series.trim (r : Series k s i h) (l : m ≤ i) :
    ∃ v, Series k s m v := by
  obtain ⟨f,e,_,q,u⟩ := r
  exact ⟨f m,f,e,rfl,fun j z => q j (z.trans_le l),fun j z => u j (z.trans l)⟩

/-- The constant absorbs one extra block and the finite initial cost.
The same constant works at all precisions and widths. -/
theorem long_series :
    ∃ K : ℕ, ∀ k s m : ℕ, 11130*(s+K)+4567*m ≤ 11130*k →
      ∃ h, Series k s m h := by
  obtain ⟨B,p,w⟩ := cheap_words
  refine ⟨3*B+5,fun k s m l => ?_⟩
  have a := Nat.mod_add_div m B
  have e := Nat.mod_lt m p
  rw [mul_comm B] at a
  have t : m ≤ (m/B+1)*B := by rw [Nat.succ_mul (m/B) B]; omega
  obtain ⟨y,b,h,r,_⟩ := blocks (w B le_rfl)
    (show 11130*(s+2*B+5)+4567*((m/B+1)*B) ≤ 11130*k by rw [Nat.succ_mul (m/B) B]; omega)
  exact r.history.trim t

end
end Delays
end ConjectureLab.Collatz
