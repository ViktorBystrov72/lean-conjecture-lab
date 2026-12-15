module

public import ConjectureLab.CollatzDyadicMinTree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average branching and change of the clock distribution
-/

@[expose] public section
namespace ConjectureLab.Collatz.DyadicMin

open Finset Filter Partners Frontier Savings Spectrum
open scoped Classical BigOperators

noncomputable section

variable {n m b B D N h k i j x y z p q a t u v d r s w l : ℕ} {c : ℝ}


open SlopeLaw

def width (d v : ℕ) := (gaps d v).card

theorem gap_set (d v : ℕ) : gaps d v = Icc 1 (width d v) ∧ 2 ∣ width d v := by
  obtain ⟨j,_,h⟩ := consecutive d v
  have e : gaps d v = Icc 1 (2*j) := by
    ext k
    rw [mem_gaps,mem_Icc,h]
  have w : width d v = 2*j := by
    rw [width,e,Nat.card_Icc,Nat.add_sub_cancel]
  rw [w,e]
  exact ⟨rfl,dvd_mul_right _ _⟩

theorem allowed_iff : Allowed d v k ↔ 1 ≤ k ∧ k ≤ width d v := by
  rw [← mem_gaps,(gap_set d v).1,mem_Icc]

theorem by_parent {M : Type*} [AddCommMonoid M] (h : 0 < d) (f : ℕ → M) :
    ∑ v ∈ units d, ∑ k ∈ gaps d v, f (child d v k) =
      ∑ w ∈ units (d+1), f w := by
  rw [sum_sigma']
  apply sum_bij (fun p _ => child d p.1 p.2)
  · exact fun _ a => (edge (mem_sigma.mp a).2).unit
  · rintro ⟨v,k⟩ a ⟨u,i⟩ b e
    have p := edge (mem_sigma.mp a).2
    have q := edge (mem_sigma.mp b).2
    rw [e] at p
    obtain ⟨rfl,rfl⟩ := p.parent q
    rfl
  · intro w a
    obtain ⟨v,u,k,p,b⟩ := onto h a
    exact ⟨⟨v,k⟩,mem_sigma.mpr ⟨u,p⟩,(edge p).unique b⟩
  exact fun _ _ => rfl

theorem average (h : 0 < d) :
    ∑ v ∈ units d, width d v = 3 * (units d).card := by
  have e := by_parent h (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] at e
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  change ∑ v ∈ units (i+1), (gaps (i+1) v).card = _
  rw [e,Census.unit_card,Census.unit_card,pow_succ]
  ring

theorem distribution {M : Type*} [AddCommMonoid M] (h : 0 < d) (f : ℕ → M) :
    ∑ w ∈ units (d+1), f (clock (d+1) w) =
      ∑ v ∈ units d, ∑ k ∈ Icc 1 (width d v), f (clock d v+k) := by
  rw [← by_parent h (fun w => f (clock (d+1) w))]
  refine sum_congr rfl fun v _ => ?_
  rw [← (gap_set d v).1]
  exact sum_congr rfl fun k a => congrArg f ((edge a).time h)

end
end ConjectureLab.Collatz.DyadicMin
