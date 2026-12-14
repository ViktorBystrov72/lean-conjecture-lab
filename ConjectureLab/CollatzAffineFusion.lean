module

public import ConjectureLab.CollatzPositionExample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Restoring equal labels on two affine branches

Once the first bits of the original start are fixed, every
additional free binary digit moves a branch of odd count a by
a multiple of 3^a. We can work entirely with nonnegative shifts.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Fusion
open Finset

noncomputable section

open Partners Savings

variable {a b c d i j t z x y u v H L : ℕ}

/-- z selects a common extension of two branches after different
numbers of odd inputs. Both the value and the final count agree. -/
def Fuse (a b x y H : ℕ) :=
  ∃ z t : ℕ, t ≤ H ∧ orbit shortcut t (3^a*z+x) = orbit shortcut t (3^b*z+y) ∧
    a + oddSteps t (3^a*z+x) = b + oddSteps t (3^b*z+y)

theorem Fuse.symm (f : Fuse a b x y H) : Fuse b a y x H := by
  obtain ⟨z,t,l,p,q⟩ := f
  exact ⟨z,t,l,p.symm,q.symm⟩

theorem Fuse.later (f : Fuse a b x y H) (h : H ≤ L) : Fuse a b x y L := by
  obtain ⟨z,t,l,p,q⟩ := f
  exact ⟨z,t,l.trans h,p,q⟩

theorem same_base (a x : ℕ) : Fuse a a x x 0 := ⟨0,0,le_rfl,rfl,rfl⟩

/-- After t steps each subsequent choice of a multiple of 2^t
in the parameter gives the entire new affine branch. -/
theorem shift (p : Path t i (3^a*z+x) u) (m : ℕ) :
    Path t i (3^a*(2^t*m+z)+x) (3^(a+i)*m+u) := by
  rw [show 3^a*(2^t*m+z)+x=2^t*(3^a*m)+(3^a*z+x) by ring]
  unfold Path
  rw [oddSteps_affine,orbit_shortcut_affine,p.2,p.1,pow_add]
  exact ⟨by ring,rfl⟩

theorem Fuse.pull (p : Path t i (3^a*z+x) u) (q : Path t j (3^b*z+y) v)
    (g : Fuse (a+i) (b+j) u v H) : Fuse a b x y (t+H) := by
  obtain ⟨m,s,le,e,l⟩ := g
  have h := shift p m
  have k := shift q m
  refine ⟨2^t*m+z,t+s,by omega,?_,?_⟩
  · rw [shortcut_orbit_add,shortcut_orbit_add t s (_+y),h.1,k.1,e]
  · rw [oddSteps_add,oddSteps_add t s (_+y),h.1,k.1,h.2,k.2,← add_assoc,← add_assoc,l]

/-- An affine branch with odd slope can be put into any given
binary residue class. -/
theorem select (a x t c : ℕ) :
    ∃ z, 3^a*z+x ≡ c [MOD 2^t] := by
  let r := 2^t*x+c
  obtain ⟨m,_,e⟩ := Routing.mod_solve a (2^t) r (Routing.pow32 _ _) x
  have l : x ≤ r+2^t*m :=
    ((Nat.le_mul_of_pos_left x (Nat.two_pow_pos t)).trans
      (Nat.le_add_right _ c)).trans (Nat.le_add_right _ _)
  obtain ⟨z,h⟩ := (Nat.modEq_iff_dvd' l).mp e.symm
  have b : 3^a*z+x=r+2^t*m := by omega
  refine ⟨z,?_⟩
  rw [b,Nat.ModEq,Nat.add_mul_mod_self_left]
  unfold r
  rw [Nat.mul_add_mod]

private theorem step_three {n : ℕ} (h : n%8=2 ∨ n%8=4 ∨ n%8=5) :
    oddSteps 3 n = 1 ∧ orbit shortcut 3 n = (3*n+4)/8 := by
  have split : 2^3*(n/8)+n%8=n := Nat.div_add_mod n 8
  have u := oddSteps_affine 3 (n/8) (n%8)
  have v := orbit_shortcut_affine 3 (n/8) (n%8)
  rw [split] at u v
  rcases h with e | e | e
  · rw [e] at u v
    change oddSteps 3 n=1 at u
    change orbit shortcut 3 n=3*(n/8)+1 at v
    exact ⟨u,by omega⟩
  · rw [e] at u v
    change oddSteps 3 n=1 at u
    change orbit shortcut 3 n=3*(n/8)+2 at v
    exact ⟨u,by omega⟩
  · rw [e] at u v
    change oddSteps 3 n=1 at u
    change orbit shortcut 3 n=3*(n/8)+2 at v
    exact ⟨u,by omega⟩

/-- A direct version of the mod-eight displacement construction.
For odd d the two words each have one odd input, at different
positions. For even d start both words with a halving. -/
theorem shrink (a x : ℕ) (p : 0 < d) :
    ∃ z t i u v, 0 < t ∧ t ≤ 3 ∧ i ≤ 1 ∧ 2*v ≤ d ∧
      Path t i (3^a*z+x) u ∧ Path t i (3^a*z+(x+d)) (u+v) := by
  by_cases h : d%2=0
  · obtain ⟨z,e⟩ := select a x 1 0
    change (3^a*z+x)%2=0 at e
    let f := 3^a*z+x
    refine ⟨z,1,0,f/2,d/2,by decide,by decide,by decide,by omega,?_,?_⟩
    · have b := halves 1 (f/2)
      rwa [show 2^1*(f/2)=3^a*z+x by unfold f; norm_num; omega] at b
    · have b := halves 1 (f/2+d/2)
      rwa [show 2^1*(f/2+d/2)=3^a*z+(x+d) by unfold f; norm_num; omega] at b
  let r := if d%8=1 then 4 else if d%8=3 then 2 else 5
  obtain ⟨z,e⟩ := select a x 3 r
  let f := 3^a*z+x
  change f%8=r%8 at e
  have l : f%8=2 ∨ f%8=4 ∨ f%8=5 := by unfold r at e; split_ifs at e <;> omega
  have m : (f+d)%8=2 ∨ (f+d)%8=4 ∨ (f+d)%8=5 := by
    unfold r at e
    split_ifs at e <;> omega
  obtain ⟨b,u⟩ := step_three l
  obtain ⟨c,v⟩ := step_three m
  let A := (3*f+4)/8
  let B := (3*(f+d)+4)/8
  refine ⟨z,3,1,A,B-A,by decide,by decide,by decide,?_,⟨u,b⟩,?_⟩
  · unfold B A
    unfold r at e
    split_ifs at e <;> omega
  · rw [← add_assoc,show A+(B-A)=B by unfold A B; omega]
    exact ⟨v,c⟩



/-- An equal-count pair at distance below 2^L can be synchronized
in at most 3L additional shortcuts regardless of the common count. -/
theorem equal_right (a x : ℕ) (low : d < 2^L) : Fuse a a x (x+d) (3*L) := by
  induction L generalizing a x d with
  | zero =>
    rw [pow_zero] at low
    rw [show d=0 by omega,add_zero]
    exact same_base _ _
  | succ L ih =>
    rcases Nat.eq_zero_or_pos d with rfl | pd
    · exact (same_base _ _).later (Nat.zero_le _)
    obtain ⟨z,t,i,u,v,_,l,_,lt,p,q⟩ := shrink a x pd
    rw [pow_succ] at low
    exact (Fuse.pull p q (ih _ _ (by omega : v < 2^L))).later (by omega)

theorem equal_count (a : ℕ) (l : x ≤ y+H) (r : y ≤ x+H) (s : H < 2^L) :
    Fuse a a x y (3*L) := by
  rcases le_total x y with f | f
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le f
    exact equal_right _ _ (by omega)
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le f
    exact (equal_right _ _ (by omega)).symm


end
end Fusion
end ConjectureLab.Collatz
