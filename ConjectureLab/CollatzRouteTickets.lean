module

public import ConjectureLab.CollatzRouteIndex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Charging stopped paths to carry words
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

variable {z : ℝ} {u : List Bool}

theorem stopped_width (a : u ∈ flips j) (q : 0 < v.length)
    (r : skip h (u++v) = j) : width u ≤ h ∧ h < width u+164 := by
  have l := mem_flips.mp a
  have s := skipped h (u++v)
  rw [r,List.length_append,← l,List.take_left] at s
  exact ⟨s.2.1,s.2.2 (by omega)⟩

theorem ticket_bound (hz : 0 ≤ z) (a : u ∈ flips j) (q : 0 < v.length)
    (l : j+v.length ≤ n) (x : ℕ) :
    (if skip (height n x) (u++v) = j then z^hits n x (u++v) else 0) ≤
      ∑ i ∈ range 164, ∑ e ∈ words alphabet v.length, ticket n x z v j i e u := by
  have pos (i : ℕ) (e : List ℤ) := ticket_nonneg hz n x v j i e u
  split
  · rename_i r
    obtain ⟨p,b⟩ := stopped_width a q r
    let i := height n x - width u
    let e := digits (n-j) (ancestor n x u) v
    have li : i ∈ range 164 := mem_range.mpr (by unfold i; omega)
    have le : e ∈ words alphabet v.length :=
      mem_words.mpr ⟨digits_length _ _ _,digits_mem (by omega) _⟩
    have hi : width u + i = height n x := by unfold i; omega
    have he : admissible n x v i j e := ⟨l,u,a,hi,rfl⟩
    have f := mem_flips.mp a
    have d := (no_wrap (by omega) p).1
    apply le_trans _ (single_le_sum (fun i _ => sum_nonneg (fun e _ => pos i e)) li)
    apply le_trans _ (single_le_sum (fun e _ => pos i e) le)
    rw [hits_append]
    simp only [ticket,he,hi,↓reduceIte,hits,d,marks_zero,f,zero_add,one_mul,e,le_refl]
  exact sum_nonneg (fun i _ => sum_nonneg (fun e _ => pos i e))

theorem collect (g : x ∈ active b n) (hz : 0 ≤ z) (l : v.length = readout (height n x))
    (q : k ≤ n) :
    (∑ j ∈ starts (height n x) k, 𝔼 u ∈ flips j,
      if skip (height n x) (u++v) = j then z^hits n x (u++v) else 0) ≤
      164*(256*(3/4:ℝ)^readout (height n x))*
        ∑ e ∈ words alphabet v.length, z^marks e := by
  let J := starts (height n x) k
  let E := words alphabet v.length
  let f := ticket n x z v
  calc
    _ ≤ ∑ j ∈ J, 𝔼 u ∈ flips j, ∑ i ∈ range 164, ∑ e ∈ E, f j i e u := by
      apply sum_le_sum
      intro j hj
      have := mem_starts.mp hj
      have := readout_min (height n x)
      exact expect_le_expect (fun u hu => ticket_bound hz hu (by omega) (by omega) x)
    _ = ∑ i ∈ range 164, ∑ e ∈ E, ∑ j ∈ J, 𝔼 u ∈ flips j, f j i e u := by
      simp only [expect_sum_comm]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ _i ∈ range 164, ∑ e ∈ E, (256*(3/4:ℝ)^readout (height n x))*z^marks e :=
      sum_le_sum (fun _ hi => sum_le_sum (fun e _ => ticket_sum g hz (mem_range.mp hi) l J e))
    _ = _ := by
      rw [← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,← mul_assoc]

end
end ConjectureLab.Collatz.Route
