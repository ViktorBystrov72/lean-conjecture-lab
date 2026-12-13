module

public import ConjectureLab.CollatzItineraryTransport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Consecutive visits on integer orbits

A chain starts at a marked shortcut input and includes every visit
through the final endpoint. Its initial coordinate is below its
model upper endpoint and can miss the lower endpoint by at most the
margin after rescaling.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Itinerary
open Finset

noncomputable section

open Choices Cuts Partners Savings Frontier Markers Separation Tally Transitions

inductive Chain : ℕ → ℕ → ℕ → List ℕ → Prop
  | single {x a c : ℕ} (high : 8192 ≤ x) (m : c ∈ words) (head : x/3^a=c) : Chain x a c []
  | extend {x a b t : ℕ} {i j : Slot} {w : List ℕ}
      (hop : Hop 8192 (path x) t i j a b) (tail : Chain (path x t) b (word j) w) :
      Chain x a (word i) (word j :: w)

variable {x a b c n : ℕ} {w : List ℕ} {l r : ℚ}

theorem head_bounds : x/3^a=c ↔
    (3:ℚ)^a*c ≤ x ∧ (x:ℚ) < 3^a*((c:ℚ)+1) := by
  constructor
  · intro h
    obtain ⟨u,v⟩ := cylinder_bounds h
    exact ⟨by exact_mod_cast u,by exact_mod_cast (show x < _ from v)⟩
  · rintro ⟨u,v⟩
    have lo : 3^a*c ≤ x := by exact_mod_cast u
    have hi : x < 3^a*(c+1) := by exact_mod_cast v
    rw [mul_comm] at lo hi
    exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hi))
      ((Nat.le_div_iff_mul_le (by positivity)).mpr lo)

theorem Chain.first (h : Chain x a c w) : 8192 ≤ x ∧ c ∈ words ∧ x/3^a=c := by
  cases h with
  | single p m e => exact ⟨p,m,e⟩
  | extend g _ => exact ⟨g.high 0 (Nat.zero_le _),List.get_mem _ _,g.first⟩

theorem Chain.interval (h : Chain x a c w) :
    ∃ l r, Cell c w l r ∧ 3^a*l < (x:ℚ)+margin w.length ∧ (x:ℚ) < 3^a*r := by
  induction h with
  | @single x a c _ m p =>
    obtain ⟨l,r⟩ := head_bounds.mp p
    exact ⟨_,_,.single m,l.trans_lt (lt_add_of_pos_right _ (by unfold margin; positivity)),r⟩
  | @extend x a b t i j w g _ ih =>
    obtain ⟨l,r,u,lo,hi⟩ := ih
    have tie := (g.difference (by decide)).1
    rw [path_weight] at tie
    have m := g.true_graph
    obtain ⟨p,q⟩ := transport_back (e := entry i j t) m tie lo hi
    obtain ⟨v,z⟩ := head_bounds.mp (show x/3^a=word i from g.first)
    refine ⟨_,_,.extend (e := entry i j t) m u,?_,?_⟩
    · rw [List.length_cons,mul_max_of_nonneg _ _ (by positivity : (0:ℚ) ≤ 3^a)]
      exact max_lt (v.trans_lt (lt_add_of_pos_right _ (by unfold margin; positivity))) p
    · rw [mul_min_of_nonneg _ _ (by positivity : (0:ℚ) ≤ 3^a)]
      exact lt_min z q

theorem Cell.positive (g : Cell c w l r) (deep : 48*w.length ≤ a)
    (lo : 3^a*l < (x:ℚ)+margin w.length) (hi : (x:ℚ) < 3^a*r) : l < r := by
  rcases g.distinct.lt_or_gt with h|h
  · exact h
  · have t := g.grid.2.gap g.grid.1 h
    have hle := mul_le_mul_of_nonneg_left t (by positivity : (0:ℚ) ≤ 3^(a-24*w.length))
    rw [mul_add,mul_one,← mul_assoc,← mul_assoc,← pow_add,
      Nat.sub_add_cancel (by omega : 24*w.length ≤ a)] at hle
    have le : margin w.length ≤ 3^(a-24*w.length) :=
      pow_le_pow_right₀ (by decide : (1:ℚ) ≤ 3) (by omega)
    linarith

theorem Chain.listed (h : Chain x a c w) (deep : 48*w.length ≤ a) :
    c :: w ∈ catalogue (w.length+1) := by
  obtain ⟨l,r,g,lo,hi⟩ := h.interval
  obtain ⟨u,v⟩ := g.read le_rfl (g.positive deep lo hi)
  rw [← v]
  exact route_mem u


end
end Itinerary
end ConjectureLab.Collatz
