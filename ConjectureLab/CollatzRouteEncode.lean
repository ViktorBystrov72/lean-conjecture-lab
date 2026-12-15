module

public import ConjectureLab.CollatzRouteCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Encoding the carry prefix and recovering its frequency
-/

@[expose] public section
namespace ConjectureLab.Collatz.Route

open Finset
open scoped Classical BigOperators

noncomputable section

variable {b n m h k i j x y p t : ℕ} {a : Bool} {w v : List Bool}

variable {d r : ℕ} {f : List ℤ}

theorem prepend_valid {e : List ℤ} (hp : 0 < t) (hj : j < 2^t)
    (he : e.length = t) (hm : ∀ i ∈ e, i ∈ alphabet) (hf : f ∈ codes d) :
    List.replicate j 0 ++ e ++ f ∈ codes (t+d) :=
  prepend hp hj (mem_words.mpr ⟨he,hm⟩) hf

theorem encode_one (q : w.length ≤ n) (e : chunk (height n x) w = w.length)
    (a : f ∈ codes d) : digits n x w ++ f ∈ codes (readout (height n x)+d) := by
  let h := height n x
  let j := skip h w
  let u := w.take j
  let v := w.drop j
  have t : j + readout h = w.length := e
  have k : u.length = j := List.length_take.trans (min_eq_left (by omega))
  have l : v.length = readout h := by unfold v; rw [List.length_drop]; omega
  have r : width u ≤ height n x := (skipped h w).2.1
  have c := (no_wrap (by omega) r).1
  have m := digits_mem (n := n-j) (w := v) (by omega) (ancestor n x u)
  have z : j < 2^readout h := by
    have : 162*j ≤ h := skip_le h w
    have := readout_pow h
    omega
  rw [show digits n x w = digits n x (u++v) by rw [show u++v=w from List.take_append_drop ..],
    digits_append,c,k]
  apply prepend_valid (lt_of_lt_of_le (by decide : 0 < 4) (readout_min h)) z _ m a
  rw [digits_length]
  exact l

theorem encode (s : Slice b m r n w.length) (x : ℕ) :
    ∃ u ∈ codes (charge r n x w), u.take r = (digits n x w).take r := by
  induction r using Nat.strong_induction_on generalizing n w x with
  | ind r ih =>
    by_cases p : 0 < r
    · obtain ⟨u,v,rfl,e⟩ := split_word (s.fits p x w (mem_flips.mpr rfl))
      rw [List.length_append] at s
      have h := s.depth
      have pos := chunk_pos (height n x) u
      have d := s.rest (show u.length ≤ u.length + v.length by omega)
      rw [Nat.add_sub_cancel_left] at d
      obtain ⟨f,a,c⟩ := ih (r-u.length) (by omega) d (ancestor n x u)
      rw [charge_add p e]
      refine ⟨digits n x u ++ f,encode_one (by omega) e a,?_⟩
      rw [digits_append,List.take_append,List.take_append,digits_length,c]
    rw [show r = 0 by omega,no_charge]
    exact ⟨[],by simp [codes],rfl⟩

theorem take_digits (r n x : ℕ) (w : List Bool) :
    (digits n x w).take r = digits n x (w.take r) := by
  induction w generalizing r n x with
  | nil => simp [digits]
  | cons a w ih => cases r <;> simp [digits,ih]

theorem recover_slice (p : 128 ≤ m) (hw : w.length = m)
    (u : x < 27^(2*m)) (v : y < 27^(2*m))
    (e : (digits (2*m) x w).take (m/2) = (digits (2*m) y w).take (m/2)) : x = y := by
  rw [take_digits,take_digits] at e
  have a := (width_bounds (w.take (m/2))).1
  rw [List.length_take,hw,min_eq_left (by omega)] at a
  exact recover (by rw [List.length_take]; omega) (by omega) u v e

end
end ConjectureLab.Collatz.Route
