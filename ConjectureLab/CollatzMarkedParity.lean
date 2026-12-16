module

public import ConjectureLab.CollatzMarkedJump
public import ConjectureLab.CollatzCylinders
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A parity word from the same truncated recursion

The optional second output lets us compare two bounded states with one
window of bits. No list of states is computed by the recursion.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Marked

open Bernstein Partners Delays

variable {x y i j k l n m B : ℕ}

/-- Return the summary and concatenate the two parity words. -/
def transcript : ℕ → ℕ → Summary × List Bool
  | 0,x => (extend (leaf (x%4)) (x/4),[decide (x%2 ≠ 0)])
  | j+1,x =>
    let k := 2^j
    let r := x%2^(k+k+1)
    let left := transcript j r
    let right := transcript j left.1.value
    (extend (join k left.1 right.1) (x/2^(k+k+1)),left.2 ++ right.2)

theorem transcript_first (j x : ℕ) : (transcript j x).1 = evaluate j x := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [transcript,evaluate,ih]

theorem transcript_length (j x : ℕ) : (transcript j x).2.length = 2^j := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [transcript,List.length_append,ih,pow_succ,Nat.mul_two]

theorem bit_mod (x : ℕ) (l : i < k) :
    itinerary (x%2^(k+1)) i = itinerary x i := by
  have h (z q : ℕ) : itinerary z i = itinerary (2^(k+1)*q+z) i := by
    obtain ⟨m,r⟩ : ∃ m, k+1=i+(1+m) := ⟨k-i,by omega⟩
    simp only [itinerary,r,pow_add,mul_assoc,orbit_shortcut_affine]
    have v : 3^oddSteps i z * (2^1*(2^m*q)) = 2*(3^oddSteps i z * 2^m * q) := by
      ring
    rw [v]
    simp
  simpa only [Nat.div_add_mod] using h (x%2^(k+1)) (x/2^(k+1))

theorem transcript_get (x : ℕ) (l : i < 2^j) :
    (transcript j x).2[i]? = some (itinerary x i) := by
  induction j generalizing i x with
  | zero =>
    rw [show i=0 by simpa using l]
    rfl
  | succ j ih =>
    rw [pow_succ,Nat.mul_two] at l
    let k := 2^j
    let r := x%2^(k+k+1)
    let a := transcript j r
    have e : a.2.length=k := transcript_length j r
    have f : orbit shortcut k r = a.1.value := by
      rw [show a.1 = evaluate j r from transcript_first j r]
      exact (evaluate_valid j r).lastValue
    rw [← bit_mod x l]
    change (a.2 ++ (transcript j a.1.value).2)[i]? = some (itinerary r i)
    rcases lt_or_ge i k with t|t
    · rw [List.getElem?_append_left (by omega : i < a.2.length)]
      exact ih _ t
    rw [List.getElem?_append_right (by omega : a.2.length ≤ i),e]
    have b : i-k < 2^j := by change i < k+k at l; unfold k at *; omega
    rw [ih _ b,← f,← drop_itinerary]
    simp only [Bernstein.drop,Nat.add_sub_of_le t]

theorem bounded_prefix (a : x < 2^l) (b : y < 2^l) :
    (∀ i < l, itinerary x i = itinerary y i) ↔ x = y := by
  refine ⟨fun h => ?_,fun e _ _ => by rw [e]⟩
  have v := (represents_iff _ x).mpr rfl l
  have w := (residue_iff_prefix _ y l).mpr h
  simpa only [Nat.ModEq,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b] using same_residue v w

theorem state_lt (h : x < 2^n) (i : ℕ) : orbit shortcut i x < 2^(n+i) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    have r (y : ℕ) : shortcut y ≤ 2*y := by unfold shortcut; split <;> omega
    rw [← Nat.add_assoc,pow_succ,shortcut_orbit_add]
    exact lt_of_le_of_lt (r _) (by omega)

/-- L bits suffice to distinguish all states with index at most B. -/
def width (x B : ℕ) := Nat.clog 2 (x+1) + B

def depth (x B : ℕ) := Nat.clog 2 (width x B + B)

def text (x B : ℕ) := (transcript (depth x B) x).2

theorem width_bound (x : ℕ) (h : i ≤ B) : orbit shortcut i x < 2^width x B := by
  have u := Nat.le_pow_clog (show 1 < 2 by decide) (x+1)
  have v := state_lt (show x < 2^Nat.clog 2 (x+1) by omega) i
  exact v.trans_le (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left h _))

theorem text_get (x : ℕ) (h : i ≤ B) (v : j < width x B) :
    (text x B)[i+j]? = some (itinerary (orbit shortcut i x) j) := by
  have t := Nat.le_pow_clog (show 1 < 2 by decide) (width x B + B)
  rw [text,transcript_get x (show i+j < 2^depth x B by unfold depth; omega),
    ← drop_itinerary]
  rfl

/-- Compare the final window with the one starting at i. -/
def sameWindow (x B i : ℕ) : Prop :=
  ∀ j < width x B, (text x B)[i+j]? = (text x B)[B+j]?

theorem sameWindow_iff (x : ℕ) (h : i ≤ B) :
    sameWindow x B i ↔ orbit shortcut i x = orbit shortcut B x := by
  rw [← bounded_prefix (width_bound x h) (width_bound x le_rfl)]
  unfold sameWindow
  exact forall_congr' fun j => forall_congr' fun v => by
    rw [text_get x h v,text_get x le_rfl v,Option.some.injEq]

end ConjectureLab.Collatz.Marked
