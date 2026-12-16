module

public import ConjectureLab.CollatzSixCode

/-!
# The exact first meeting date in every interval of length six
-/

@[expose] public section
namespace ConjectureLab.Collatz.Six

open Partners

variable {x k r c t : ℕ}

theorem last_codes (p : 1 ≤ r) (h : k+1=2^r*c) (o : c%2=1) :
    ∃ j g l f, 2 ≤ j ∧ 2 ≤ l ∧ (g=2 ∧ f=8 ∨ g=8 ∧ f=2) ∧
      ∀ y, 8*k+5 ≤ y → y ≤ 8*k+10 →
      ∃ A B, Code (3+r+1) c y A B ∧
        ((y=8*k+5 ∧ A=1+r ∧ B=0) ∨ (y=8*k+6 ∧ A=2+r ∧ B=0) ∨
         (y=8*k+7 ∧ A=3+r ∧ B=0) ∨ (y=8*k+8 ∧ A=1 ∧ B=2) ∨
         (y=8*k+9 ∧ A=j ∧ B=g) ∨ (y=8*k+10 ∧ A=l ∧ B=f)) := by
  have h₀ : 2^(3+r)*c=8*k+8 := by rw [pow_add,mul_assoc,← h]; omega
  obtain ⟨a,b,d⟩ := left h o
  have e := middle (3+r) o
  rw [h₀] at e
  have u : ∃ j g l f, 2 ≤ j ∧ 2 ≤ l ∧ (g=2 ∧ f=8 ∨ g=8 ∧ f=2) ∧
      Code (3+r+1) c (8*k+9) j g ∧ Code (3+r+1) c (8*k+10) l f := by
    rcases right o (3+r) with ⟨m,w,m₁,m₂⟩|⟨m,w,m₁,m₂⟩ <;> rw [h₀] at m₁ m₂
    · exact ⟨_,_,_,_,by omega,by omega,by omega,m₁,m₂⟩
    exact ⟨_,_,_,_,by omega,by omega,by omega,m₁,m₂⟩
  obtain ⟨j,g,l,f,pj,pl,gf,s,v⟩ := u
  exact ⟨j,g,l,f,pj,pl,gf,by
    intro y lo hi
    rcases (show y=8*k+5 ∨ y=8*k+6 ∨ y=8*k+7 ∨ y=8*k+8 ∨ y=8*k+9 ∨ y=8*k+10
        by omega) with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,_,a,by omega⟩
    · exact ⟨_,_,b,by omega⟩
    · exact ⟨_,_,d,by omega⟩
    · exact ⟨_,_,e,by omega⟩
    · exact ⟨_,_,s,by omega⟩
    exact ⟨_,_,v,by omega⟩⟩

/-- The codes at date n+1 differ even in the cases where some counts
already agree. -/
theorem last_separate (p : 1 ≤ r) (h : k+1=2^r*c) (o : c%2=1) :
    Separate (8*k+5) (3+r+1) := by
  obtain ⟨j,g,l,f,pj,pl,gf,entry⟩ := last_codes p h o
  intro y z lo lt hi m
  obtain ⟨A,B,i,w⟩ := entry y lo (by omega)
  obtain ⟨D,F,i',w'⟩ := entry z (by omega) (by omega)
  obtain ⟨rfl,rfl⟩ := i.agree i' m
  omega

theorem late (p : 1 ≤ r) (h : k+1=2^r*c) (o : c%2=1) :
    Earliest (8*k+5) (3+r+2) := by
  have u : 2 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) p
  have m := Nat.le_mul_of_pos_right (2^r) (by omega : 0 < c)
  refine ⟨?_,fun _ hi => (last_separate p h o).before (by omega)⟩
  rcases residue_five (by omega : 1 ≤ k) h o with a|a <;>
    exact ⟨_,_,by unfold Pair; omega,a⟩

def date (x : ℕ) : ℕ :=
  if x%8 ≤ 4 then 3 else if x%16=13 then (x+3).factorization 2+2 else 4

theorem exceptional (e : x%16=13) :
    Earliest x ((x+3).factorization 2+2) := by
  let k := x/8
  have f : x=8*k+5 ∧ (k+1)%2=0 := by unfold k; omega
  obtain ⟨r,c,o,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show k+1≠0 by omega) 2 (by decide)
  have p : 1 ≤ r := by
    by_contra! l
    rw [show r=0 by omega,pow_zero,one_mul] at h
    omega
  have a : x+3=2^(3+r)*c := by rw [pow_add,mul_assoc,← h]; omega
  rw [a,Nat.factorization_mul (Nat.two_pow_pos _).ne' (by omega),Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd o,
    add_zero,f.1]
  exact late p h (by omega)

theorem exact_date (p : 8 ≤ x) : Earliest x (date x) := by
  unfold date
  split
  · exact early_three p (by omega)
  split
  · exact exceptional (by omega)
  exact early_four p (by omega)

theorem earliest_iff (p : 8 ≤ x) : Earliest x t ↔ t = date x := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ exact_date p⟩
  have m := exact_date p
  rcases lt_trichotomy t (date x) with l|l|l
  · obtain ⟨y,z,⟨a,b,d,_⟩,g⟩ := h.1
    exact (m.2 _ l _ _ a b d g.1).elim
  · exact l
  obtain ⟨y,z,⟨a,b,d,_⟩,g⟩ := m.1
  exact (h.2 _ l _ _ a b d g.1).elim

end ConjectureLab.Collatz.Six
