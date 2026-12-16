module

public import ConjectureLab.CollatzSixThreshold

/-!
# Uniqueness at the first collision

The three codes from the lower side are the only ones that can
coalesce at the next step. The code entries 2 and 8 on the other
side cannot change into one another under multiplication by three.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Six

open Partners

variable {x y z t k r c a b d f u v : ℕ}

private theorem first_step (h : Meet (t+1) y z) (s : ¬Meet t y z) :
    (oddSteps t y+1=oddSteps t z ∧ orbit shortcut t z=3*orbit shortcut t y+1) ∨
    (oddSteps t z+1=oddSteps t y ∧ orbit shortcut t y=3*orbit shortcut t z+1) := by
  obtain ⟨e,g⟩ := h
  rw [shortcut_orbit_add t 1 y,shortcut_orbit_add t 1 z] at e
  rw [oddSteps_add,oddSteps_add] at g
  unfold Meet at s
  by_cases i : orbit shortcut t y%2=0 <;> by_cases j : orbit shortcut t z%2=0 <;>
    simp [orbit,shortcut,oddSteps,i,j] at e g <;> omega

private theorem cross (p : Code t c y a b) (q : Code t c z d f)
    (h : Meet (t+1) y z) (s : ¬Meet t y z) :
    (a+1=d ∧ f=3*b) ∨ (d+1=a ∧ b=3*f) := by
  have u := p.value
  have v := q.value
  rcases first_step h s with ⟨w,l⟩|⟨w,l⟩
  · left
    rw [p.count,q.count] at w
    rw [l,← w,pow_succ',mul_assoc] at v
    omega
  right
  rw [p.count,q.count] at w
  rw [l,← w,pow_succ',mul_assoc] at u
  omega

private theorem possible (p : 1 ≤ r) (h : k+1=2^r*c) (o : c%2=1)
    (l : 8*k+5 ≤ y) (lt : y < z) (u : z ≤ 8*k+10) (m : Meet (3+r+2) y z) :
    (y=8*k+5 ∧ z=8*k+6) ∨ (y=8*k+6 ∧ z=8*k+7) := by
  obtain ⟨j,g,l',f,_,_,gf,entry⟩ := last_codes p h o
  obtain ⟨A,B,i,w⟩ := entry y l (by omega)
  obtain ⟨D,F,i',w'⟩ := entry z (by omega) u
  have e := cross i i' m (last_separate p h o y z l lt u)
  have b₀ : B=0 ∨ B=2 ∨ B=8 := by omega
  have f₀ : F=0 ∨ F=2 ∨ F=8 := by omega
  have a : B=0 ∧ F=0 := by clear w w' gf; omega
  omega

/-- At most one unordered pair, including pairs at distance three to five. -/
def Unique (x t : ℕ) :=
  ∀ y z u v, x ≤ y → y < z → z ≤ x+5 → x ≤ u → u < v → v ≤ x+5 →
    Meet t y z → Meet t u v → y=u ∧ z=v

theorem late_unique (p : 1 ≤ r) (h : k+1=2^r*c) (o : c%2=1) :
    Unique (8*k+5) (3+r+2) := by
  have exclude : ¬Meet (3+r+2) (8*k+5) (8*k+7) := by
    intro m
    have := possible p h o (by omega) (by omega) (by omega) m
    omega
  intro y z u v l lt hi l' lt' hi' m m'
  rcases possible p h o l lt hi m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases possible p h o l' lt' hi' m' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact (exclude ⟨m.1.trans m'.1,m.2.trans m'.2⟩).elim
  · exact (exclude ⟨m'.1.trans m.1,m'.2.trans m.2⟩).elim
  exact ⟨rfl,rfl⟩

private def Only (x t a b : ℕ) :=
  ∀ i j : Fin 6, i < j → orbit shortcut t (x+i.val)=orbit shortcut t (x+j.val) →
    oddSteps t (x+i.val)=oddSteps t (x+j.val) → i.val=a ∧ j.val=b

private instance (x t a b : ℕ) : Decidable (Only x t a b) := by
  unfold Only
  infer_instance

private theorem lift_only (e : x=2^t*k+r) (h : Only r t a b)
    (l : x ≤ y) (lt : y < z) (u : z ≤ x+5) (m : Meet t y z) : y=x+a ∧ z=x+b := by
  obtain ⟨o,v⟩ := m
  let i : Fin 6 := ⟨y-x,by omega⟩
  let j : Fin 6 := ⟨z-x,by omega⟩
  have h₁ : y=2^t*k+(r+i.val) := by unfold i; dsimp; omega
  have h₂ : z=2^t*k+(r+j.val) := by unfold j; dsimp; omega
  rw [h₁,h₂,oddSteps_affine,oddSteps_affine] at v
  rw [h₁,h₂,orbit_shortcut_affine,orbit_shortcut_affine,v] at o
  have w := h i j (by change y-x < z-x; omega) (Nat.add_left_cancel o) v
  omega

private theorem short_unique (e : x=2^t*k+r) (h : Only r t a b) : Unique x t := by
  intro y z u v l lt hi l' lt' hi' m m'
  have := lift_only e h l lt hi m
  have := lift_only e h l' lt' hi' m'
  omega

theorem unique (p : 8 ≤ x) : Unique x (date x) := by
  unfold date
  split
  · have f : ∀ i : Fin 8, i.val ≤ 4 → Only i.val 3 (4-i.val) (5-i.val) := by decide +kernel
    exact short_unique (by omega : x=2^3*(x/8)+x%8) (f ⟨x%8,by omega⟩ (by dsimp; omega))
  split
  · let k := x/8
    have f : x=8*k+5 ∧ (k+1)%2=0 := by unfold k; omega
    obtain ⟨r,c,o,h⟩ := Nat.exists_eq_pow_mul_and_not_dvd
      (show k+1≠0 by omega) 2 (by decide)
    have pos : 1 ≤ r := by
      by_contra! l
      rw [show r=0 by omega,pow_zero,one_mul] at h
      omega
    have a : x+3=2^(3+r)*c := by rw [pow_add,mul_assoc,← h]; omega
    rw [a,Nat.factorization_mul (Nat.two_pow_pos _).ne' (by omega),Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd o,
      add_zero,f.1]
    exact late_unique pos h (by omega)
  have f : ∀ i : Fin 16, 5 ≤ i.val%8 → i.val ≠ 13 →
      Only i.val 4 (if i.val < 8 then 8-i.val else 18-i.val)
        (if i.val < 8 then 10-i.val else 19-i.val) := by decide +kernel
  exact short_unique (by omega : x=2^4*(x/16)+x%16)
    (f ⟨x%16,by omega⟩ (by dsimp; omega) (by dsimp; omega))

end ConjectureLab.Collatz.Six
