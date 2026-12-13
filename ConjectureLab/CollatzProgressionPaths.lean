module

public import ConjectureLab.CollatzProgressionWords
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Exact inverse times from arbitrary odd progressions

Cancel the ternary multiplier in the full path equation after
obtaining the path at ternary precision d. Any extra odd inputs
can be supplied at the target end, keeping the initial residue.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Progressions
open Finset

noncomputable section

open Positions Frontier Partners Savings

variable {m M d t v a b x y j s : ℕ}

def Routes (m d t : ℕ) : Prop :=
  ∀ v, ¬3 ∣ v → ∀ b, ∃ y, Path t d y v ∧ y ≡ b [MOD m]

theorem exact_path :
    (∃ y, Path t d y v ∧ y ≡ b [MOD m]) ↔
      ∃ w, Pattern t d w ∧ 3^d*b+w ≡ 2^t*v [MOD m*3^d] := by
  constructor
  · rintro ⟨y,p,e⟩
    obtain ⟨w,q,f⟩ := of_path p
    refine ⟨w,q,?_⟩
    rw [← f,mul_comm m]
    exact (e.symm.mul_left' _).add_right _
  · rintro ⟨w,q,f⟩
    have l : 3^(0+d) ∣ m*3^d := by rw [zero_add]; exact dvd_mul_left _ _
    obtain ⟨y,p,_,e⟩ := q.realize (f.of_dvd l)
    rw [← e,mul_comm m] at f
    have g := Nat.ModEq.add_right_cancel (Nat.ModEq.refl w) f
    exact ⟨_,p,(Nat.ModEq.mul_left_cancel' (by positivity) g).symm⟩

theorem Spans.routes (h : Spans m d t) (p : 0<m) (hd : 0<d) : Routes m d t := by
  intro v u b
  obtain ⟨x,_,e⟩ := solve (a := 1) (by positivity : 0 < m*3^d) (by simp) (3^d*b) (2^t*v)
  rw [one_mul] at e
  have f := dvd_pow_self 3 hd.ne'
  have q : ¬3 ∣ x := by
    intro l
    exact scale_unit u t ((e.dvd_iff (dvd_mul_of_dvd_right f m)).mp
      (dvd_add (dvd_mul_of_dvd_left f b) l))
  obtain ⟨z,g,k⟩ := h x q
  exact exact_path.mpr ⟨_,g,(k.add_left _).trans e⟩

theorem spans_iff (odd : ¬2 ∣ m) (hd : 0<d) (b : ℕ) :
    Spans m d t ↔ ∀ v, ¬3 ∣ v → ∃ y, Path t d y v ∧ y ≡ b [MOD m] := by
  refine ⟨fun h v u => h.routes (by omega) hd v u b,?_⟩
  intro h x u
  have pm : 0<m := by omega
  have c : m.Coprime (2^t) := (Nat.prime_two.coprime_iff_not_dvd.mpr odd).symm.pow_right t
  obtain ⟨v,_,e⟩ := solve (by positivity : 0 < m*3^d)
    (Nat.coprime_mul_iff_left.mpr ⟨c,Routing.pow32 d t⟩) 0 (3^d*b+x)
  rw [zero_add] at e
  have f := dvd_pow_self 3 hd.ne'
  have a := dvd_mul_of_dvd_left f b
  have q : ¬3 ∣ v := by
    intro l
    have := (e.dvd_iff (dvd_mul_of_dvd_right f m)).mp (dvd_mul_of_dvd_right l (2^t))
    omega
  obtain ⟨w,r,k⟩ := exact_path.mp (h v q)
  exact ⟨w,r,Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) (k.trans e)⟩

theorem Routes.divide (h : Routes M d t) (q : m ∣ M) : Routes m d t := by
  intro v u b
  obtain ⟨y,p,e⟩ := h v u b
  exact ⟨_,p,e.of_dvd q⟩

theorem Routes.extra (h : Routes m d t) (p : 4*j ≤ s) :
    Routes m (d+j) (t+s) := by
  intro v u b
  obtain ⟨x,q,g⟩ := supplied j v u
  obtain ⟨y,l,e⟩ := h (2^(s-4*j)*x) (scale_unit q _) b
  have f := (halves (s-4*j) x).join g
  rw [zero_add,Nat.sub_add_cancel p] at f
  exact ⟨_,l.join f,e⟩

theorem odd_routes (u : ¬2 ∣ m) (size : m ≤ 3^j) :
    Routes m (2*j+1) (8*m*(2*j+1)) :=
  (odd_budget u size).routes (by omega) (by omega)

end
end Progressions
end ConjectureLab.Collatz
