module

public import ConjectureLab.CollatzDigitBlocks
public import ConjectureLab.CollatzDigitPlacement
import Mathlib.Tactic.Positivity

/-!
# One state realizes all pairs of clock residues

The state is independent of the modulus and the target. Both the time
and the ratio of the start to the target have uniform finite bounds.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Digit
open Route Finset
noncomputable section

variable {σ : Type*} {s : ℕ → σ} {c : σ}
variable {P B J m b : ℕ}

/-- Uniform realization of all first-arrival clock residues at a fixed
reader state. The bound applies both to the time and the scale factor. -/
def Universal (s : ℕ → σ) (c : σ) (m K : ℕ) : Prop :=
  ∀ z, ¬3 ∣ z → ∀ r < m, ∀ u < m,
    ∃ y t d : ℕ, s y = c ∧ z < y ∧ y ≤ K*z ∧ 0 < t+d ∧ t+d ≤ K ∧
      t%m = r ∧ d%m = u ∧ Fusion.First t d y z

theorem Recurs.universal (f : Recurs s c P B J) (hb : 1 < B) (hj : 0 < J)
    (hm : 0 < m) : ∃ K > 0, Universal s c m K := by
  let n := 2*J
  have h : 1 ≤ n := by unfold n; omega
  have r : 2*J < 2^n := Nat.lt_two_pow_self
  obtain ⟨C,_,w⟩ := LinearRoute.windows
  obtain ⟨K,a⟩ := centers hm hb P (C*n) (2*(P+1))
  refine ⟨2^K+K,by positivity,?_⟩
  intro z hz u hu v hv
  have l : 0 < z := by omega
  obtain ⟨t,d,k,g,o,e,p,q,L⟩ := a z l u hu v hv
  have i : early d ≤ t := by unfold early Routing.clock; omega
  obtain ⟨S,b,_,y⟩ := w n d t h g i z hz 0 (Nat.two_pow_pos _)
  obtain ⟨x,xs⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le b)
  have lo := (L.locate l o ((y x xs).2 0 (Nat.two_pow_pos _)).1).1
  have hi := (L.locate l o ((y x xs).2 _ r).1).2
  obtain ⟨j,dj,cj⟩ := f k x lo hi.le
  obtain ⟨a₁,a₂⟩ := (y x xs).2 j (dj.trans r)
  have high := a₂.2.2 0 (by omega)
  have size : x+j ≤ 2^K*z := calc
    x+j ≤ 3^d*(x+j) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ 2^t*z := a₁.1
    _ ≤ 2^K*z := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨x+j,t,d,cj,high,size.trans (Nat.mul_le_mul_right _ (by omega)),by omega,
    e.trans (Nat.le_add_left _ _),p,q,a₂⟩

theorem Reader.universal [Finite σ] (h : Reader b s) (v : 1 < b) :
    ∃ c : σ, ∀ m > 0, ∃ K > 0, Universal s c m K := by
  obtain ⟨c,_,_,_,_,e,g,f⟩ := h.recurrent v
  exact ⟨c,fun _ hm => f.universal e g hm⟩

end
end ConjectureLab.Collatz.Digit
