module

public import ConjectureLab.CollatzDigitEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A packing inequality in terms of changes of the clock pair

An observer may prescribe a different set of target dates at each
input, subject only to a local bound on how many translations can
work. The proof charges every hit to a nearby adjacent change.
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Fusion Synchronization
open scoped Classical
noncomputable section

variable {N y p a j R : ℕ} {A : ℕ → Test}

/-- Tests use zero-based input indices. The input represented by y is y+1. -/
def Width (A : ℕ → Test) (R : ℕ) : Prop :=
  ∀ a t d : ℕ, ∃ F : Finset ℕ, F.card ≤ R ∧ ∀ y p,
    a ≤ y → y < 3*(a+2) → A y (t+p) (d+odds p) → p ∈ F

def edges (N : ℕ) : Finset ℕ := (range N).filter Edge

def accepted (A : ℕ → Test) (N : ℕ) : Finset ℕ :=
  (range N).filter fun y => event (A y) (y+1)

theorem local_band (p y : ℕ) : y < 3*(source p y+1) := by
  have g : y*3^odds p < (source p y+1)*2^p :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp (Nat.lt_succ_self _)
  apply (Nat.mul_lt_mul_right (show 0 < 3^odds p by positivity)).mp
  have z := Nat.mul_lt_mul_of_pos_left (odds_high p) (Nat.succ_pos (source p y))
  linarith only [z,g]

private theorem cover (w : Width A R) (a j : ℕ) :
    ∃ F : Finset ℕ, F.card ≤ R ∧ ∀ y p,
      a ≤ source p y → source p y < a+2 → hit (A y) p (a+j+1) → p ∈ F := by
  by_cases g : ∃ t d, First t d (a+j+1) 1
  · obtain ⟨t,d,f⟩ := g
    obtain ⟨F,b,l⟩ := w a t d
    refine ⟨F,b,?_⟩
    intro y p u v z
    apply l y p (u.trans (source_le _ _)) (by have := local_band p y; omega)
    by_contra bad
    unfold hit at z
    rw [obs_of_first _ f,no (show ¬shift (A y) p (odds p) t d from bad)] at z
    exact zero_ne_one z
  refine ⟨∅,by simp,?_⟩
  intro y p _ _ z
  have e : ¬event (shift (A y) p (odds p)) (a+j+1) := by
    rintro ⟨t,d,f,_⟩
    exact g ⟨t,d,f⟩
  unfold hit obs at z
  rw [no e] at z
  exact (zero_ne_one z).elim

private theorem reached (w : Width A R) (l : event (A y) (y+1)) :
    ∃ p a, charged (A y) y p a := by
  choose F _b h using cover w
  by_contra bad
  have f (p : ℕ) : atSource (A y) p y := by
    induction p with
    | zero =>
      rw [atSource,source_zero,hit,odds_zero,shift_zero]
      exact yes l
    | succ p ih => exact of_not_not fun g => bad (exit_edge ih g)
  let U := (range (y+1)).biUnion fun a => F a 0
  obtain ⟨k,b⟩ := exists_nat_subset_range U
  have e : k ∈ U := mem_biUnion.mpr ⟨source k y,mem_range.mpr (Nat.lt_succ_of_le
    (source_le k y)),h _ 0 y k le_rfl (by omega) (f k)⟩
  exact (Nat.lt_irrefl k) (mem_range.mp (b e))

/-- The factor 12 is two endpoints times at most six preimages of a
pair of adjacent sources. No logarithm estimate enters this bound. -/
theorem packing (w : Width A R) (N : ℕ) :
    (accepted A N).card ≤ 12*R*(edges N).card := by
  choose F b h using cover w
  let picks (a j : ℕ) := (F a j).biUnion (fiber N a)
  let pool (a : ℕ) := (range 2).biUnion (picks a)
  have e : accepted A N ⊆ (edges N).biUnion pool := by
    intro y hy
    obtain ⟨r,l⟩ := mem_filter.mp hy
    obtain ⟨p,a,g,u,v,z⟩ := reached w l
    have m : a < N := (u.trans (source_le p y)).trans_lt (mem_range.mp r)
    refine mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_range.mpr m,g⟩,?_⟩
    have t : y ∈ fiber N a p := mem_filter.mpr ⟨r,u,v⟩
    rcases z with z | z
    · exact mem_biUnion.mpr ⟨0,mem_range.mpr (by decide),mem_biUnion.mpr
        ⟨p,h a 0 y p u v z,t⟩⟩
    exact mem_biUnion.mpr ⟨1,mem_range.mpr (by decide),mem_biUnion.mpr
      ⟨p,h a 1 y p u v z,t⟩⟩
  have c (a j : ℕ) : (picks a j).card ≤ R*6 :=
    (card_biUnion_le_card_mul _ (fiber N a) 6 (fun p _ => fiber_card N a p)).trans
      (Nat.mul_le_mul_right _ (b a j))
  have d (a : ℕ) : (pool a).card ≤ 2*(R*6) := by
    simpa using card_biUnion_le_card_mul (range 2) (picks a) (R*6) (fun j _ => c a j)
  exact ((card_le_card e).trans
    (card_biUnion_le_card_mul _ pool (2*(R*6)) (fun a _ => d a))).trans_eq (by ring)

end
end ConjectureLab.Collatz.ClockLaw
