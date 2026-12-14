module

public import ConjectureLab.CollatzItineraryChains
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# From an interval to actual consecutive visits

One margin at the right endpoint suffices to force all labels.
The balance relation at each pair of endpoints excludes visits
between them.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

variable {x a b c t h z : ℕ} {w : List ℕ} {l r : ℚ} {i j : Slot}

theorem consecutive (f : Fits i j t h z) (hi : ∀ k ≤ t, 8192 ≤ path x k)
    (first : x/3^a=word i) (last : path x t/3^b=word j) (tie : oddSteps t x+a=b+h) :
    Hop 8192 (path x) t i j a b := by
  have u : Mark (path x 0) i a := first
  have v : Mark (path x t) j b := last
  have bal := between_marks (fun k l => (by decide : 297 ≤ 8192).trans (hi k l))
    (fun k _ => path_step _ k) u v
  rw [path_weight] at bal
  have one : visits (path x) t=1 := by have := f.balance; omega
  refine ⟨f.pos,hi,fun k _ => path_step _ k,u,v,?_⟩
  intro k pk lk yes
  classical
  obtain ⟨d,eq⟩ := card_eq_one.mp one
  have p : 0=d := mem_singleton.mp (eq ▸ (mem_filter.mpr ⟨mem_range.mpr f.pos,u.visit⟩))
  have q : k=d := mem_singleton.mp (eq ▸ (mem_filter.mpr ⟨mem_range.mpr lk,yes⟩))
  omega

theorem Cell.head (g : Cell c w l r) (lo : 3^a*l ≤ (x:ℚ))
    (hi : (x:ℚ)+margin w.length ≤ 3^a*r) : x/3^a=c := by
  obtain ⟨_,p,q⟩ := g.bounds
  apply head_bounds.mpr
  exact ⟨(mul_le_mul_of_nonneg_left p (by positivity)).trans lo,
    (lt_add_of_pos_right _ (by unfold margin; positivity)).trans_le
      (hi.trans (mul_le_mul_of_nonneg_left q (by positivity)))⟩

theorem Cell.force (g : Cell c w l r) (deep : 24*w.length ≤ a)
    (lo : 3^a*l ≤ (x:ℚ)) (hi : (x:ℚ)+margin w.length ≤ 3^a*r)
    (high : ∀ k ≤ 38*w.length, 8192 ≤ path x k) : Chain x a c w := by
  have fst := g.head lo hi
  induction g generalizing x a with
  | single m => exact .single (high 0 (Nat.zero_le _)) m fst
  | @extend e w l r m tail ih =>
    let t := e.2.2.1
    have tmax : t ≤ 38 := (exponents _ m).2.1
    have hmax := (exponents _ m).2.2
    rw [List.length_cons] at deep hi high
    let b := oddSteps t x+a-e.2.2.2
    have tie : oddSteps t x+a=b+e.2.2.2 := (Nat.sub_add_cancel (by omega)).symm
    obtain ⟨s,v⟩ := transport m tie w.length
    rw [mul_max_of_nonneg _ _ (by positivity : (0:ℚ) ≤ 3^a),max_le_iff] at lo
    rw [mul_min_of_nonneg _ _ (by positivity : (0:ℚ) ≤ 3^a),le_min_iff] at hi
    have bot := s l lo.2
    have top := v r hi.2
    have last := tail.head bot top
    have high' (k : ℕ) (lk : k ≤ 38*w.length) : 8192 ≤ path (path x t) k := by
      rw [path,path,← shortcut_orbit_add]
      exact high _ (by omega)
    have rest := ih (by omega : 24*w.length ≤ b) bot top high' last
    obtain ⟨i,j,u,q,f⟩ := seed_check _ m
    rw [u] at fst ⊢
    rw [q] at last rest ⊢
    exact .extend (consecutive f (fun k lk => high _ (by unfold t at tmax; omega))
      fst last tie) rest


end
end Itinerary
end ConjectureLab.Collatz
