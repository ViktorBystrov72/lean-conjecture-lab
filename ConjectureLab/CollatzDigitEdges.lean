module

public import ConjectureLab.CollatzDigitBand

/-!
# Charging an exit from a translated test to an adjacent clock change
-/

@[expose] public section
namespace ConjectureLab.Collatz.ClockLaw
open Finset Fusion Synchronization
open scoped Classical
noncomputable section

variable {p y z a i : ℕ} {A : Test}

/-- Zero-based edge number a means the two starts a+1 and a+2.
Nonarrival is a single extra symbol shared by all unsuccessful starts. -/
def Edge (a : ℕ) : Prop := ∃ S : Test, obs S (a+1) ≠ obs S (a+2)

theorem first_edge : Edge 0 := by
  let S : Test := fun t _ => t=0
  have x : First 0 0 1 1 := ⟨⟨rfl,rfl⟩,rfl,fun _ t => by omega⟩
  refine ⟨S,?_⟩
  change obs S 1 ≠ obs S (2*0+2)
  rw [even_obs,obs_of_first _ x,obs_of_first _ x]
  simp [mark,shift,S]

def hit (A : Test) (p x : ℕ) : Prop := obs (shift A p (odds p)) x = 1

def atSource (A : Test) (p y : ℕ) : Prop := hit A p (source p y+1)

def pays (A : Test) (p y a : ℕ) : Prop :=
  Edge a ∧ a ≤ y ∧ y < a+2 ∧ (hit A p (a+1) ∨ hit A p (a+2))

def charged (A : Test) (y p a : ℕ) : Prop := pays A p (source p y) a

private theorem disagree (l : hit A p (a+1)) (r : ¬hit A p (a+2)) :
    Edge a := ⟨_,fun e => r (e.symm.trans l)⟩

private theorem disagree' (l : ¬hit A p (a+1)) (r : hit A p (a+2)) :
    Edge a := ⟨_,fun e => l (e.trans r)⟩

private theorem pair (l : hit A p (y+1)) (h : y / 2 = i) :
    hit A p (2*i+1) ∨ hit A p (2*i+2) := by
  rcases (show y+1 = 2*i+1 ∨ y+1 = 2*i+2 by omega) with d | d
  · exact Or.inl (d ▸ l)
  exact Or.inr (d ▸ l)

private theorem at_pair (l : hit A p (y+1)) (h : y / 2 = i)
    (e : Edge (2*i)) : pays A p y (2*i) :=
  ⟨e,by omega,by omega,pair l h⟩

private theorem down (l : hit A p (y+1)) (r : ¬hit A (p+1) (z+1))
    (h : y / 2 = i) (q : odds (p+1) = odds p) (d : z=y/2) :
    pays A p y (2*i) := by
  have w : ¬hit A p (2*i+2) := by
    intro f
    apply r
    unfold hit
    rw [d,h,q]
    unfold hit at f
    rwa [even_obs,shift_add,Nat.add_zero] at f
  exact at_pair l h (disagree ((pair l h).resolve_right w) w)

private theorem up (l : hit A p (y+1)) (r : ¬hit A (p+1) (z+1))
    (h : y / 2 = i) (q : odds (p+1) = odds p+1) (d : z/3=y/2) :
    pays A p y (2*i) ∨ ∃ a, pays A (p+1) z a := by
  by_cases j : i=0
  · exact Or.inl (at_pair l h (by rw [j,Nat.mul_zero]; exact first_edge))
  by_cases w : hit A p (2*i+1)
  · have f : hit A (p+1) (3*i+2) := by
      unfold hit at w ⊢
      rw [q]
      rwa [odd_obs _ (by omega : 0 < i),shift_add] at w
    have v := d.trans h
    have c : z+1 ≠ 3*i+2 := by
      intro g
      apply r
      rwa [g]
    right
    rcases (show z+1=3*i+1 ∨ z+1=3*i+1+2 by omega) with e | e
    · rw [e] at r
      exact ⟨3*i,disagree' r f,by omega,by omega,Or.inr f⟩
    rw [e] at r
    have g : hit A (p+1) (3*i+1+1) := f
    exact ⟨3*i+1,disagree g r,by omega,by omega,Or.inl g⟩
  exact Or.inl (at_pair l h (disagree' w ((pair l h).resolve_left w)))

theorem local_exit (l : hit A p (y+1)) (r : ¬hit A (p+1) (z+1))
    (d : odds (p+1) = odds p → z=y/2)
    (u : odds (p+1) = odds p+1 → z/3=y/2) :
    (∃ a, pays A p y a) ∨ ∃ a, pays A (p+1) z a := by
  rcases odds_step p with q | q
  · exact Or.inl ⟨_,down l r rfl q (d q)⟩
  rcases up l r rfl q (u q) with v | v
  · exact Or.inl ⟨_,v⟩
  exact Or.inr v

/-- At the first failed transfer, either the old or the new pair
of starts records a clock change. -/
theorem exit_edge (l : atSource A p y) (r : ¬atSource A (p+1) y) :
    ∃ p' a, charged A y p' a := by
  rcases local_exit l r (fun q => source_down q y) (fun q => source_up q y) with v | v
  · exact ⟨p,v⟩
  exact ⟨p+1,v⟩

end
end ConjectureLab.Collatz.ClockLaw
