module

public import ConjectureLab.CollatzPalindromeMinimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A complete description by a length and a prefix count
-/

@[expose] public section
namespace ConjectureLab.Collatz.Palindrome

open Filter Finset LeadTrit Real LogTwoThree

noncomputable section

variable {x y t d s i j k m n q : ℕ}

def Signature (q x : ℕ) : Prop :=
  rank q = ones q x + 1 ∧ ∀ i < q, rank i = ones i x

theorem minimal_iff : Minimal q x ↔ Record q ∧ Signature q x := by
  refine ⟨fun h => ⟨h.record,h.total,fun _ a => h.prefix a⟩,?_⟩
  rintro ⟨⟨p,w⟩,e,h⟩
  have u (i : ℕ) (l : i < q) : drift i x = residue i := by
    rw [by_ones,residue,h i l]
  have v : drift q x = log 3 + residue q := by
    rw [by_ones,residue,e,diff,diff,Nat.cast_add,Nat.cast_one]
    ring
  refine ⟨by linarith only [v,(residue_bounds p).1],fun i t a b => ?_⟩
  have g := drift_add i t x
  rcases a.eq_or_lt with c|c
  · rcases Nat.eq_zero_or_pos t with rfl|l
    · simp [drift,count]; exact log_pos (by norm_num)
    rw [c,v,u _ (by omega)] at g
    linarith only [g,w i (by omega) (by omega)]
  have z : 0 ≤ residue i := (rank_iff (t:=i)).mp rfl |>.1
  have r : residue (i+t) < log 3 := (rank_iff (t:=i+t)).mp rfl |>.2
  rw [u _ c,u _ (by omega)] at g
  linarith only [g,z,r]

theorem same_signature (a : Signature q x) (b : Signature q y) (l : i < q) :
    bit (orbit shortcut i x) = bit (orbit shortcut i y) := by
  have u := ones_step i x
  have v := ones_step i y
  rw [← a.2 _ l] at u
  rw [← b.2 _ l] at v
  by_cases e : i+1 < q
  · rw [← a.2 _ e] at u
    rw [← b.2 _ e] at v
    omega
  obtain rfl := show q = i+1 by omega
  have c := a.1
  have d := b.1
  omega

theorem extraction (p : 0 < x) :
    ¬Broad n x ↔ ∃ i q, i+q ≤ n+1 ∧ Minimal q (orbit shortcut i x) := by
  classical
  rw [obstruction p]
  refine ⟨?_,fun ⟨i,q,a,h⟩ => ⟨i,q,a,h.high⟩⟩
  intro w
  have g : ∃ q, ∃ i, i+q ≤ n+1 ∧ log 3 ≤ drift q (orbit shortcut i x) := by
    obtain ⟨i,t,a,u⟩ := w
    exact ⟨t,i,a,u⟩
  obtain ⟨i,a,h⟩ := Nat.find_spec g
  refine ⟨i,Nat.find g,a,h,?_⟩
  intro j t l b
  rw [← shortcut_orbit_add]
  exact lt_of_not_ge (fun u => Nat.find_min g b ⟨i+j,by omega,u⟩)

theorem every_repeat (p : 0 < x) (h : ¬InjectiveOrbit x) :
    ∃ i q, Minimal q (orbit shortcut i x) := by
  obtain ⟨t,a⟩ := unbounded p h (log 3)
  have u := (obstruction (n:=t) p).mpr ⟨0,t,by omega,a.le⟩
  obtain ⟨i,q,_,l⟩ := (extraction p).mp u
  exact ⟨i,q,l⟩

end
end ConjectureLab.Collatz.Palindrome
