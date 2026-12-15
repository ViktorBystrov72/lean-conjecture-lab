module

public import ConjectureLab.CollatzRouteAllocation
public import ConjectureLab.CollatzQueryClasses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint intervals of simultaneous first arrival at prescribed clocks
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

open Partners Positions Fusion

variable {d r s z u X L D B T : ℕ}

open Census

def Packed (n d t z c : ℕ) : Prop :=
  ∃ S : Finset ℕ, 2^(d/165) ≤ S.card ∧ Apart (2^n-1) S ∧
    ∀ x ∈ S, x%2^n = c ∧ ∀ i < 2^n, Fusion.First t d (x+i) z

theorem pack (h : Channels n d t) (a : family z k B m)
    (e : D = d+B*m) (f : T = t+(k*m+reserve k)) (g : D/165 ≤ m*(B/165+2))
    (l : r < 2^n) : Packed n D T z r := by
  obtain ⟨S,c,q⟩ := a
  choose! F low first using fun x (hx : x ∈ S) => h x (q x hx).1 r l
  have unique (x) (hx : x ∈ S) (y) (hy : y ∈ S) (i) (u : i < 2^n)
      (j) (v : j < 2^n) (eq : F x+i = F y+j) : x=y :=
    (first x hx i u).1.1.symm.trans (by rw [eq]; exact (first y hy j v).1.1)
  have inj : Set.InjOn F ↑S :=
    fun x hx y hy eq => unique x hx y hy 0 (Nat.two_pow_pos _) 0 (Nat.two_pow_pos _) eq
  refine ⟨S.image F,?_,?_,?_⟩
  · rw [card_image_of_injOn inj]
    exact (Nat.pow_le_pow_right (by decide) g).trans c
  · intro X hX Y hY i hi j hj eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hY
    have p := Nat.two_pow_pos n
    exact congrArg F (unique x hx y hy i (by omega) j (by omega) eq)
  intro X hX
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
  refine ⟨low x hx,fun i hi => ?_⟩
  rw [f,e]
  exact ((higher_of_first (first x hx i hi)).join (q x hx).2.2).first

/-- Width and multiplicity at the uniform inverse slope, with the
two clocks, target and residue all prescribed. -/
theorem intervals {q : ℕ} (p : 0 < q) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ d t, n^(q+1) ≤ d^q → Routing.clock d ≤ t →
      ∀ z, ¬3 ∣ z → ∀ r < 2^n, Packed n d t z r := by
  obtain ⟨B,k,b⟩ := block_exists
  filter_upwards [b.room p] with n h
  intro d t g f z u r l
  obtain ⟨H,a,e⟩ := h d g
  obtain ⟨m,c,v,w⟩ := b.allocate e f
  have j := a (D := d-B*m) (T := t-(k*m+reserve k)) (by omega) (by omega)
  exact pack j (b.tree u m) (by omega) (by omega) c l

end
end ConjectureLab.Collatz.Route
