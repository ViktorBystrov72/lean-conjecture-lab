module

public import ConjectureLab.CollatzQueryMarker
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# An affine block with the last multiple-of-four position

For k shortcuts the additional two-coordinate mark needs only one
more input bit beyond the k bits used for the parity word.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Marked

open Partners Delays

variable {x y t d i j k l m n s u v D B : ℕ}

abbrev Tag := Option (ℕ × ℕ)

/-- The tag contains an input index and the odd count before that input. -/
def Last (k x : ℕ) : Tag → Prop
  | none => ∀ i < k, ¬4 ∣ orbit shortcut i x
  | some (i,u) => i<k ∧ 4 ∣ orbit shortcut i x ∧ oddSteps i x = u ∧
      ∀ j, i<j → j<k → ¬4 ∣ orbit shortcut j x

structure Summary where
  odds : ℕ
  value : ℕ
  tag : Tag
deriving DecidableEq

structure Valid (k x : ℕ) (p : Summary) : Prop where
  count : oddSteps k x = p.odds
  lastValue : orbit shortcut k x = p.value
  mark : Last k x p.tag

variable {p q : Summary} {g h : Tag}

def joinTag (k u : ℕ) (g : Tag) : Tag → Tag
  | none => g
  | some (i,d) => some (k+i,u+d)

def join (k : ℕ) (p q : Summary) : Summary :=
  ⟨p.odds+q.odds,q.value,joinTag k p.odds p.tag q.tag⟩

theorem Last.append (a : Last k x g) (b : Last l (orbit shortcut k x) h) :
    Last (k+l) x (joinTag k (oddSteps k x) g h) := by
  cases h with
  | none =>
    have r (i : ℕ) (lo : k ≤ i) (hi : i < k+l) : ¬4 ∣ orbit shortcut i x := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
      rw [shortcut_orbit_add]
      exact b j (by omega)
    rw [joinTag]
    cases g with
    | none =>
      intro i hi
      rcases lt_or_ge i k with w|w
      · exact a i w
      exact r i w hi
    | some g =>
      obtain ⟨i,u⟩ := g
      obtain ⟨v,s,e,f⟩ := a
      refine ⟨by omega,s,e,fun j t h => ?_⟩
      rcases lt_or_ge j k with w|w
      · exact f j t w
      exact r j w h
  | some h =>
    obtain ⟨i,u⟩ := h
    obtain ⟨v,s,e,f⟩ := b
    rw [joinTag,Last]
    refine ⟨by omega,by rwa [shortcut_orbit_add],by rw [oddSteps_add,e],?_⟩
    intro j t w
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ j by omega)
    rw [shortcut_orbit_add]
    exact f _ (by omega) (by omega)

theorem Valid.append (a : Valid k x p) (b : Valid l p.value q) :
    Valid (k+l) x (join k p q) := by
  refine ⟨by rw [oddSteps_add,a.lastValue,a.count,b.count]; rfl,
    by rw [shortcut_orbit_add,a.lastValue,b.lastValue]; rfl,?_⟩
  have r := b.mark
  rw [← a.lastValue] at r
  simp only [join,← a.count]
  exact a.mark.append r

theorem shift_inside (h : i < k) (x q : ℕ) :
    oddSteps i (2^(k+1)*q+x) = oddSteps i x ∧
    (4 ∣ orbit shortcut i (2^(k+1)*q+x) ↔ 4 ∣ orbit shortcut i x) := by
  obtain ⟨m,r⟩ : ∃ m, k+1=i+(2+m) := ⟨k-i-1,by omega⟩
  rw [r,pow_add,mul_assoc,oddSteps_affine,orbit_shortcut_affine]
  have v : 3^oddSteps i x * (2^(2+m)*q) = 4*(3^oddSteps i x * 2^m * q) := by
    rw [pow_add]
    ring
  rw [v]
  exact ⟨rfl,by omega⟩

theorem Last.shift (h : Last k x g) (q : ℕ) :
    Last k (2^(k+1)*q+x) g := by
  cases g with
  | none => exact fun i l z => h i l ((shift_inside l x q).2.mp z)
  | some g =>
    obtain ⟨i,u⟩ := g
    obtain ⟨v,s,e,f⟩ := h
    have t := shift_inside v x q
    exact ⟨v,t.2.mpr s,t.1.trans e,fun j l r z => f j l r ((shift_inside r x q).2.mp z)⟩

def extend (p : Summary) (q : ℕ) : Summary :=
  ⟨p.odds,p.value+2*3^p.odds*q,p.tag⟩

theorem Valid.extend (a : Valid k x p) (q : ℕ) :
    Valid k (2^(k+1)*q+x) (Marked.extend p q) := by
  refine ⟨?_,?_,a.mark.shift q⟩
  · rw [pow_succ,mul_assoc,oddSteps_affine]
    exact a.count
  rw [pow_succ,mul_assoc,orbit_shortcut_affine,a.lastValue,a.count]
  simp only [Marked.extend]
  ring

theorem Valid.lift (a : Valid k (x%2^(k+1)) p) :
    Valid k x (Marked.extend p (x/2^(k+1))) := by
  have t := a.extend (x/2^(k+1))
  rwa [Nat.div_add_mod] at t

/-- Without the extra bit a final even input may be 0 or 2 modulo 4. -/
theorem tag_needs_bit (k : ℕ) :
    (2^(k+1)*2) % 2^(k+1) = 2^(k+1) % 2^(k+1) ∧
    (4 ∣ orbit shortcut k (2^(k+1)*2)) ∧ ¬4 ∣ orbit shortcut k (2^(k+1)) := by
  have r : orbit shortcut k (2^(k+1)*2)=4 := by
    rw [pow_succ,mul_assoc]
    exact (halves k 4).1
  have t : orbit shortcut k (2^(k+1)) = 2 := by
    rw [pow_succ]
    exact (halves k 2).1
  simp [r,t]

end ConjectureLab.Collatz.Marked
