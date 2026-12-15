module

public import ConjectureLab.CollatzRouteInversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd positions with gaps in the interval from two to 108
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Real

open Mixing
open scoped ComplexConjugate

variable {s d r u R : ℕ}

/-- The first odd position is zero. The final gap has lower bound
s, while the other gaps have lower bound two. -/
inductive Spaced : ℕ → ℕ → ℕ → ℕ → Prop where
  | nil (s : ℕ) : Spaced s 0 0 0
  | snoc {s k t d u : ℕ} (prev : Spaced 2 k d u) (lo : k+s ≤ t) (hi : t ≤ k+108) :
      Spaced s t (d+1) (3*u+2^k)

theorem Spaced.pattern (p : Spaced s t d u) (h : 2 ≤ s) : Positions.Pattern t d u := by
  induction p with
  | nil => exact .nil _
  | snoc _ _ _ ih => exact (ih le_rfl).snoc (by omega)

theorem Spaced.start (l : 2 ≤ k) (q : k ≤ 108) : Spaced 2 k 1 1 := by
  simpa using (Spaced.nil 2).snoc (s := 2) (t := k) (by omega) (by omega)

theorem Spaced.packet (p : Spaced 2 (n+2*i) d u)
    (li : i < 27) (lj : j < 27) (lk : k < 27) (l : s+160 ≤ R) (q : R ≤ 216) :
    Spaced s (n+R) (d+3) (27*u+2^n*(9*4^i+3*2^54*4^j+2^108*4^k)) := by
  have a := p.snoc (t := n+54+2*j) (s := 2) (by omega) (by omega)
  have b := a.snoc (t := n+108+2*k) (s := 2) (by omega) (by omega)
  convert b.snoc (t := n+R) (s := s) (by omega) (by omega) using 1
  simp only [pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
  ring

def offset (w : List Bool) (r u : ℕ) := 3^(3*w.length) + 2^r*u

theorem offset_step (w : List Bool) (a : Bool) (r u v : ℕ) :
    offset (a::w) r (3^3*u + 2^rise (a::w)*v) =
      27*offset w r u + 2^(rise (a::w)+r)*v := by
  rw [offset,offset,List.length_cons,mul_add,mul_one,pow_add,pow_add]
  ring

theorem arrival_time (ne : w ≠ []) :
    rise w + 164 = width w + 4 := by
  have := rise_balance ne
  omega

end
end ConjectureLab.Collatz.Route
