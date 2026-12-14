module

public import ConjectureLab.CollatzRoundSquare
public import ConjectureLab.CollatzRoundRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One ternary position for disjoint orbits, cycles and a first visit
-/

@[expose] public section
namespace ConjectureLab.Collatz.Rounding

open Filter Finset ResidueBounds Joint

noncomputable section

open Real Delays Periods InverseMass Savings

variable {x t d k s a b : ℕ}
variable {S : Finset ℕ} {ι : Type*} {I : Finset ι} {X P : ι → ℕ}

theorem outside (a : Separate S) (n : ℕ → ℕ) (f : Family I X P)
    (m : 1 ∉ allVertices I X P) :
    ∑ v ∈ segments S n ∪ allVertices I X P, costAt v =
      (∑ v ∈ segments S n, tax v) + ∑ v ∈ allVertices I X P, tax v := by
  rw [← sum_union (a.disjoint f n)]
  apply sum_congr rfl
  intro y h
  rw [costAt]
  apply ite_eq_left
  rcases mem_union.mp h with w|w
  · have inj := a.free n w
    obtain ⟨z,hz,g⟩ := mem_biUnion.mp w
    obtain ⟨i,_,rfl⟩ := mem_image.mp g
    have p := shortcut_positive (a.pos hz) i
    exact misses (t:=0) p (escapes_miss p inj)
  have miss := f.avoids m w
  obtain ⟨i,hi,g⟩ := mem_biUnion.mp w
  obtain ⟨k,_,rfl⟩ := mem_image.mp g
  exact misses (t:=0) (shortcut_positive (f.lap i hi).pos k) miss

theorem disjoint_bound (a : Separate S) (T : ℕ → ℕ) (f : Family I X P)
    (m : 1 ∉ allVertices I X P) :
    (∑ y ∈ S, errorTerm (T y) y) + gap (∑ i ∈ I, P i) (totalOdd I X P) ≤
      31122/100000 := by
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨n,l⟩ := a.paid T h
  have w := costAt_sum (segments S n ∪ allVertices I X P)
  rw [outside a n f m] at w
  linarith only [l,w,f.without_one m]

theorem extended_bound (a : Separate S) (T : ℕ → ℕ) (f : Family I X P)
    (m : 1 ∉ allVertices I X P) (c : Clock x t d) :
    (∑ y ∈ S, errorTerm (T y) y) + gap (∑ i ∈ I, P i) (totalOdd I X P) + errorTerm t x ≤
      31122/100000 + 91/16382 + 2/8190 + log (251/200) := by
  apply le_of_forall_pos_le_add
  intro ε h
  obtain ⟨n,l⟩ := a.paid T h
  have w := costAt_sum (segments S n ∪ allVertices I X P ∪ vertices x t)
  rw [sum_union (disjoint_clock a n f m c),outside a n f m] at w
  linarith only [l,w,f.without_one m,first c]

theorem joint_index (a : Separate S) (T : ℕ → ℕ) (f : Family I X P)
    (m : 1 ∉ allVertices I X P) (c : Clock x t d) :
    index (sources S x) ((∑ y ∈ S, T y)+(∑ i ∈ I, P i)+t) (targets S T) =
      2*(inputs S T+totalOdd I X P+d) := by
  have p : 0 < sources S x := Nat.mul_pos c.pos (prod_pos fun _ g => a.pos g)
  have q : 0 < targets S T := prod_pos fun _ g => shortcut_positive (a.pos g) _
  refine (square_interval (t:=(∑ y ∈ S, T y)+(∑ i ∈ I, P i)+t)
    (d:=inputs S T+totalOdd I X P+d) p q ?_ ?_).elim (read_index p)
  · rw [combined_log a T I X P c]
    exact add_nonneg (add_nonneg (sum_nonneg fun _ h => error_nonneg (a.pos h) _)
      f.nonneg) (error_nonneg c.pos t)
  rw [combined_log a T I X P c]
  linarith only [extended_bound a T f m c,log_room]

end
end ConjectureLab.Collatz.Rounding
