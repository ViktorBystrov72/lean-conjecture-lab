module

public import ConjectureLab.CollatzQueryLayers
import Mathlib.Tactic.Positivity

/-!
# Three distinct branches in seven ordinary steps

Above the first two layers, take seven halvings or exactly one odd
input in six shortcuts. The latter option supplies one source in
each of the two unit residues modulo three.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

noncomputable section

open Finset Partners Delays

variable {D x y k d i : ℕ}

theorem layer_four (a : y ∈ layer (D+2)) :
    ∃ t u, Path t u y 4 ∧ t+u = D := by
  obtain ⟨p,h⟩ := mem_layer.mp a
  obtain ⟨t,u,c,e⟩ := (first_iff p).mp h
  have l := oddSteps_le t y
  rw [c.path.2] at l
  match t with
  | 0 => omega
  | 1 =>
    have z : y = 2 := ends_even c.path.1
    have f := c.path.2
    rw [z,show oddSteps 1 2 = 0 from rfl] at f
    omega
  | t+2 => exact ⟨t,u,mem.mp (first_visit.mpr c),by omega⟩

theorem layer_prepend (a : y ∈ layer (D+2)) (w : Path k d x y) :
    x ∈ layer (D+2+(k+d)) := by
  obtain ⟨t,u,c,e⟩ := layer_four a
  have g := first_visit.mp (mem.mpr (w.join c))
  rw [mem_layer,show D+2+(k+d) = k+t+2+(d+u) by omega]
  exact ⟨g.pos,g.first.2⟩

def branch (x : ℕ) := if oddSteps 6 x = 0 then 0 else x%3

theorem three_sources (a : y ∈ primeLayer (D+2)) (h : i < 3) :
    ∃ x ∈ primeLayer (D+2+7), orbit step 7 x = y ∧ branch x = i := by
  obtain ⟨g,u⟩ := mem_prime.mp a
  by_cases z : i=0
  · have v := halves 7 y
    have p : oddSteps 6 (2^7*y) = 0 := (oddSteps_mono (by decide : 6 ≤ 7) _).trans_eq
      v.2 |>.antisymm (Nat.zero_le _)
    have w := layer_prepend g v
    have e := mem_prime.mpr ⟨w,Frontier.scale_unit u 7⟩
    refine ⟨2^7*y,e,?_,?_⟩
    · exact (show orbit step (7+0) (2^7*y) = y by rw [← v.2,Periods.expand,v.1])
    rw [branch,p,ite_eq_left rfl,z]
  have b : cell 1 i 6 1 y = 1 := one_period_cell u 1 i
  obtain ⟨x,f⟩ := card_pos.mp (show 0 < cell 1 i 6 1 y by rw [b]; decide)
  obtain ⟨w,r⟩ := mem_filter.mp f
  have z₁ : x%3 = i := r.trans (Nat.mod_eq_of_lt h)
  have t := mem.mp w
  have l := layer_prepend g t
  have e := mem_prime.mpr ⟨l,show ¬3 ∣ x by omega⟩
  refine ⟨x,e,?_,?_⟩
  · change orbit step (6+1) x = _
    rw [← t.2,Periods.expand,t.1]
  rw [branch,t.2,ite_eq_right (by decide),z₁]

theorem tripling (D : ℕ) : (primeLayer (D+2)).card * 3 ≤ (primeLayer (D+2+7)).card := by
  classical
  let S := primeLayer (D+2) ×ˢ range 3
  have e (p : ℕ × ℕ) (h : p ∈ S) :
      ∃ x ∈ primeLayer (D+2+7), orbit step 7 x = p.1 ∧ branch x = p.2 :=
    three_sources (mem_product.mp h).1 (mem_range.mp (mem_product.mp h).2)
  choose! f hf he hi using e
  have c : S.card = (primeLayer (D+2)).card * 3 := by unfold S; rw [card_product,card_range]
  rw [← c]
  apply card_le_card_of_injOn f (fun p h => hf p h)
  intro p a q b v
  exact Prod.ext ((he p a).symm.trans ((congrArg _ v).trans (he q b)))
    ((hi p a).symm.trans ((congrArg _ v).trans (hi q b)))

end
end ConjectureLab.Collatz.Census
