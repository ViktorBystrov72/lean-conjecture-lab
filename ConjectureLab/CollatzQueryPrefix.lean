module

public import ConjectureLab.CollatzQueryFormula
import Mathlib.Tactic.Positivity

/-!
# Prescribing both binary and ternary digits of a first-visit start

After fixing the low s bits, the remaining congruence is transferred
to the target of the prefix by the affine identity. This changes the
ternary modulus from 3^n to 3^(n+p), where p counts the prefix odds.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Census

open Finset Partners

variable {s a k d b x y n m p z : ℕ}

theorem residue_split (l : a < m) (x n b : ℕ) :
    x%(m*3^n) = (m*b+a)%(m*3^n) ↔ x%m = a ∧ x/m%3^n = b%3^n := by
  have v : 0 < m := by omega
  have u : (m*b+a)%m = a := by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt l]
  have w : (m*b+a)/m = b := by rw [Nat.mul_add_div v,Nat.div_eq_of_lt l,add_zero]
  constructor
  · intro e
    have r := congrArg (· % m) e
    have t := congrArg (· / m) e
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_mod,u] at r
    rw [Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,w] at t
    exact ⟨r,t⟩
  rintro ⟨e,f⟩
  rw [Nat.mod_mul,Nat.mod_mul,u,w,e,f]

def cylinder (s n a b k d y : ℕ) :=
  (fibre (s+k) (oddSteps s a + d) y).filter fun x =>
    x%(2^s*3^n) = (2^s*b+a)%(2^s*3^n)

theorem cylinder_mem (l : a < 2^s) :
    x ∈ cylinder s n a b k d y ↔
      x%2^s = a ∧ x/2^s%3^n = b%3^n ∧
        Path k d (3^(oddSteps s a)*(x/2^s)+orbit shortcut s a) y := by
  rw [cylinder,mem_filter,mem,residue_split l]
  have e (w : x%2^s=a) : x = 2^s*(x/2^s)+a := by rw [← w,Nat.div_add_mod]
  have g (w : x%2^s=a) : Path (s+k) (oddSteps s a + d) x y ↔
      Path k d (3^(oddSteps s a)*(x/2^s)+orbit shortcut s a) y := by
    conv_lhs => rw [e w]
    unfold Partners.Path
    rw [shortcut_orbit_add,oddSteps_add,orbit_shortcut_affine,
      oddSteps_affine,add_right_inj]
  exact ⟨fun ⟨v,w,u⟩ => ⟨w,u,(g w).mp v⟩,fun ⟨w,u,v⟩ => ⟨(g w).mpr v,w,u⟩⟩

theorem cylinder_card (l : a < 2^s) (n b k d y : ℕ) :
    (cylinder s n a b k d y).card =
      cell (oddSteps s a+n) (3^(oddSteps s a)*b+orbit shortcut s a) k d y := by
  let p := oddSteps s a
  let z := orbit shortcut s a
  have u : z < 3^p := by
    simpa only [z,p,mul_one] using shortcut_block_lt
      (show a < 2^s*1 by simpa using l)
  change _ = ((fibre k d y).filter fun v => v%3^(p+n)=(3^p*b+z)%3^(p+n)).card
  rw [pow_add]
  apply card_nbij' (fun x => 3^p*(x/2^s)+z) (fun v => 2^s*(v/3^p)+a)
  · intro x hx
    obtain ⟨_,r,h⟩ := (cylinder_mem l).mp hx
    refine mem_filter.mpr ⟨mem.mpr h,(residue_split u _ _ _).mpr ?_⟩
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt u,Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt u,add_zero,r]
    exact ⟨rfl,rfl⟩
  · intro v hv
    obtain ⟨w,h⟩ := mem_filter.mp hv
    obtain ⟨r,t⟩ := (residue_split u _ _ _).mp h
    change 2^s*(v/3^p)+a ∈ cylinder s n a b k d y
    rw [cylinder_mem l,Nat.mul_add_mod,Nat.mod_eq_of_lt l,Nat.mul_add_div (by positivity),
      Nat.div_eq_of_lt l,add_zero,t]
    change _ ∧ _ ∧ Path k d (3^p*(v/3^p)+z) y
    rw [← r,Nat.div_add_mod]
    exact ⟨rfl,rfl,mem.mp w⟩
  · intro x hx
    have r := ((cylinder_mem l).mp hx).1
    dsimp only
    rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt u,add_zero,← r,Nat.div_add_mod]
  intro v hv
  have r := ((residue_split u _ _ _).mp (mem_filter.mp hv).2).1
  dsimp only
  rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt l,add_zero,← r,Nat.div_add_mod]

end ConjectureLab.Collatz.Census
