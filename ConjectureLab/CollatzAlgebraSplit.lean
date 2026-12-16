module

import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Ring
public import ConjectureLab.CollatzArrival

/-! # Separating two affine labels over the integers -/

@[expose] public section
namespace ConjectureLab.Collatz.AlgebraSplit

private theorem nine (k m : ℕ) :
    ∃ u : ℤ, (9:ℤ)^(2^k*(2*m+1)) - 1 = 2^(k+3)*(2*u+1) := by
  induction k with
  | zero =>
    simp only [pow_zero,one_mul]
    induction m with
    | zero => exact ⟨0,by decide⟩
    | succ m ih =>
      obtain ⟨u,h⟩ := ih
      refine ⟨81*u+45,?_⟩
      have e : (9:ℤ)^(2*m+1) = 2^3*(2*u+1)+1 := by omega
      rw [show 2*(m+1)+1=2*m+1+2 by omega,pow_add,e]
      ring
  | succ k ih =>
    obtain ⟨u,h⟩ := ih
    refine ⟨u+2^(k+1)*(2*u+1)^2,?_⟩
    have e := sub_eq_iff_eq_add.mp h
    rw [show 2^(k+1)*(2*m+1)=2^k*(2*m+1)*2 by rw [pow_succ]; ring,
      pow_mul,e]
    ring

private theorem three_odd (g : ℕ) : (3:ℤ)^g % 2 = 1 := by
  induction g with
  | zero => decide
  | succ g ih => rw [pow_succ]; omega

private theorem bound {g : ℕ} (hg : 0 < g) :
    ¬ (2:ℤ)^(multiplicity 2 g+3) ∣ (3:ℤ)^g - 1 := by
  let k := multiplicity 2 g
  obtain ⟨a,ha⟩ := pow_multiplicity_dvd 2 g
  have hnot : ¬ 2 ∣ a := by
    rintro ⟨b,hb⟩
    apply pow_succ_multiplicity_not_dvd (p:=2) hg.ne'
    exact ⟨b,by rw [pow_succ,mul_assoc,← hb,← ha]⟩
  obtain ⟨m,hm⟩ : ∃ m, a=2*m+1 := ⟨a/2,by omega⟩
  obtain ⟨u,hu⟩ := nine k m
  have he : (9:ℤ)^g-1 = 2^(k+3)*(2*u+1) := by
    rw [show g=2^k*(2*m+1) from ha.trans (by rw [hm])]
    exact hu
  rintro ⟨z,hz⟩
  have ht : (2:ℤ)^(k+3)*(2*u+1)=2^(k+3)*(z*(3^g+1)) := by
    rw [← he,← mul_assoc,← hz,show (9:ℤ)=3^2 by decide,← pow_mul,mul_comm 2 g,pow_mul]
    ring
  have e := mul_left_cancel₀ (show (2:ℤ)^(k+3)≠0 by exact pow_ne_zero _ (by decide)) ht
  have a1 : 2 ∣ (3:ℤ)^g+1 := by have := three_odd g; omega
  have := dvd_mul_of_dvd_right a1 z
  rw [← e] at this
  omega


/-- At most n steps in the two-variable difference system. -/
inductive Good : ℕ → ℤ → ℕ → Prop
  | done {v : ℤ} {n : ℕ} (ne : v ≠ 0) : Good 0 v n
  | even {g n : ℕ} {v : ℤ} (h : v%2=0) (p : Good g (v/2) n) :
      Good g v (n+1)
  | odd {g n : ℕ} {v : ℤ} (h : v%2=0) (p : Good g ((3*v+3^g-1)/2) n) :
      Good g v (n+1)
  | down {g n : ℕ} {v : ℤ} (h : v%2=1) (p : Good g ((v+3^g)/2) n) :
      Good (g+1) v (n+1)
  | up {g n : ℕ} {v : ℤ} (h : v%2=1) (p : Good (g+1) ((3*v-1)/2) n) :
      Good g v (n+1)

theorem Good.mono {g n m : ℕ} {v : ℤ} (p : Good g v n) (h : n ≤ m) : Good g v m := by
  induction p generalizing m with
  | done ne => exact .done ne
  | even a _ ih => cases m with
    | zero => omega
    | succ m => exact .even a (ih (by omega))
  | odd a _ ih => cases m with
    | zero => omega
    | succ m => exact .odd a (ih (by omega))
  | down a _ ih => cases m with
    | zero => omega
    | succ m => exact .down a (ih (by omega))
  | up a _ ih => cases m with
    | zero => omega
    | succ m => exact .up a (ih (by omega))

private theorem half {g n : ℕ} (ok : ∀ v : ℤ, v%2=1 → Good g v n)
    (k : ℕ) (v : ℤ) (h : ¬ 2^(k+1) ∣ v) : Good g v (n+k) := by
  induction k generalizing v with
  | zero =>
    simp only [pow_one,zero_add,Nat.add_zero] at *
    exact ok v (by omega)
  | succ k ih =>
    by_cases e : v%2=0
    · apply Good.even e
      apply ih
      rintro ⟨z,hz⟩
      apply h
      refine ⟨z,?_⟩
      rw [pow_succ,mul_right_comm,← hz]
      omega
    exact (ok v (by omega)).mono (by omega)

private theorem make_odd {g n : ℕ} (hg : 0 < g) (ok : ∀ v : ℤ, v%2=1 → Good g v n)
    (v : ℤ) : Good g v (n+(multiplicity 2 g+2)) := by
  let k := multiplicity 2 g + 1
  by_cases h : (2:ℤ)^(k+1+1) ∣ v
  · have e : v%2 = 0 := by
      obtain ⟨z,hz⟩ := h
      rw [pow_succ,mul_right_comm] at hz
      omega
    apply Good.odd e
    apply half ok k
    rintro ⟨z,hz⟩
    obtain ⟨w,hw⟩ := h
    apply bound hg
    refine ⟨z-3*w,?_⟩
    have f := three_odd g
    change _ = 2^(k+1+1)*(z-3*w)
    rw [mul_sub, show (2:ℤ)^(k+1+1)*(3*w)=3*v by rw [hw]; ring,
        pow_succ,mul_right_comm,← hz]
    omega
  · exact half ok (k+1) v h

private theorem budget (g : ℕ) (v : ℤ) (ne : g=0 → v ≠ 0) :
    Good g v (3*g+multiplicity 2 g.factorial+3) := by
  induction g generalizing v with
  | zero => exact .done (ne rfl)
  | succ g ih =>
    rw [Nat.factorial_succ,Nat.multiplicity_mul (by omega) (Nat.factorial_ne_zero _)]
    rw [show 3*(g+1)+(multiplicity 2 (g+1)+multiplicity 2 g.factorial)+3 =
        (3*g+multiplicity 2 g.factorial+3+1)+(multiplicity 2 (g+1)+2) by omega]
    apply make_odd (by omega)
    intro u hu
    by_cases a : g=0 ∧ u= -1
    · obtain ⟨rfl,rfl⟩ := a
      apply Good.up (by decide)
      apply Good.even (by decide)
      apply Good.down (by decide)
      apply Good.down (by decide)
      exact .done (by decide)
    apply Good.down hu
    apply ih
    intro e
    rw [e,pow_zero]
    omega

/-- A linear bound on the number of controlled bits. -/
theorem separate {g : ℕ} {u : ℤ} (h : g=0 → u≠0) : Good g u (4*g+3) := by
  apply (budget g u h).mono
  have := multiplicity_factorial_le 2 g
  omega


/-- Use the same higher bits to equalize the total odd counts and leave distinct endpoints. -/
def Split (n a b A B : ℕ) : Prop :=
  ∃ s ≤ n, ∃ z < 2^s,
    a + oddSteps s (3^a*z+A) = b + oddSteps s (3^b*z+B) ∧
    orbit shortcut s (3^a*z+A) ≠ orbit shortcut s (3^b*z+B)

private theorem one_bit {a i A p : ℕ} (par : (3^a*i+A)%2=p) (s z : ℕ) :
    a + oddSteps (s+1) (3^a*(2*z+i)+A) =
      a+p+oddSteps s (3^(a+p)*z+shortcut (3^a*i+A)) ∧
    orbit shortcut (s+1) (3^a*(2*z+i)+A) =
      orbit shortcut s (3^(a+p)*z+shortcut (3^a*i+A)) := by
  have h : oddSteps 1 (3^a*i+A) = p := by
    rw [oddSteps,oddSteps]
    split <;> omega
  rw [show 3^a*(2*z+i)+A = 2^1*(3^a*z)+(3^a*i+A) by ring, add_comm s 1,
    oddSteps_add, shortcut_orbit_add, oddSteps_affine, orbit_shortcut_affine, h,
    show 3^p*(3^a*z) = 3^(a+p)*z by rw [pow_add]; ring]
  simp [orbit,add_assoc,add_comm]

private theorem Split.prev {n a b A B p q i : ℕ} (hi : i<2)
    (ha : (3^a*i+A)%2=p) (hb : (3^b*i+B)%2=q)
    (good : Split n (a+p) (b+q) (shortcut (3^a*i+A)) (shortcut (3^b*i+B))) :
    Split (n+1) a b A B := by
  obtain ⟨s,h,z,hz,e,f⟩ := good
  refine ⟨s+1,by omega,2*z+i,by rw [pow_succ]; omega,?_⟩
  rw [(one_bit ha s z).1,(one_bit hb s z).1,(one_bit ha s z).2,(one_bit hb s z).2]
  exact ⟨e,f⟩

private theorem parity (g x : ℕ) : (3^g+x)%2=(1+x)%2 := by
  have h := three_odd g
  have t : (3:ℕ)^g%2=1 := by exact_mod_cast h
  omega

private theorem choose_bit (a g A B p q : ℕ) (l : p<2) (r : q<2)
    (e : (3^g*(A:ℤ) - B)%2=((p:ℤ)-q)%2) :
    ∃ i < 2, (3^a*i+A)%2=p ∧ (3^(a+g)*i+B)%2=q ∧
      3^g*((3^a*i+A:ℕ):ℤ)-((3^(a+g)*i+B:ℕ):ℤ) = 3^g*(A:ℤ)-B := by
  have c : (3^g*(A:ℤ))%2=(A:ℤ)%2 := by
    rw [Int.mul_emod,three_odd,one_mul,Int.emod_emod]
  by_cases h : B%2=q
  · refine ⟨0,by decide,?_,?_,?_⟩
    · rw [mul_zero]; omega
    · rw [mul_zero,zero_add,h]
    · simp
  · refine ⟨1,by decide,?_,?_,?_⟩
    · rw [mul_one,parity]; omega
    · rw [mul_one,parity]; omega
    · push_cast
      rw [pow_add]
      ring

private theorem even_step {x : ℕ} (h : x%2=0) :
    2*(shortcut x:ℤ) = x := by
  unfold shortcut
  rw [ite_eq_left h]
  omega

private theorem odd_step {x : ℕ} (h : x%2=1) :
    2*(shortcut x:ℤ) = 3*x+1 := by
  unfold shortcut
  rw [ite_eq_right (by omega)]
  omega

/-- Every path can be realized by a common choice of high bits. -/
theorem Good.realize {g n : ℕ} {v : ℤ} (w : Good g v n)
    (a A B : ℕ) (e : 3^g*(A:ℤ)-B=v) : Split n a (a+g) A B := by
  induction w generalizing a A B with
  | done h =>
    refine ⟨0,by omega,0,by decide,?_,?_⟩
    · simp [oddSteps]
    · simp only [pow_zero,one_mul] at e
      simp only [orbit,mul_zero,zero_add]
      omega
  | @even g n v hu _ ih =>
    obtain ⟨i,hi,ha,hb,he⟩ := choose_bit a g A B 0 0 (by decide) (by decide) (by omega)
    apply Split.prev hi ha hb
    apply ih
    have eq := he.trans e
    apply Int.eq_ediv_of_mul_eq_right (by decide : (2:ℤ)≠0)
    linear_combination (3:ℤ)^g * (even_step ha) - (even_step hb) + eq
  | @odd g n v hu _ ih =>
    obtain ⟨i,hi,ha,hb,he⟩ := choose_bit a g A B 1 1 (by decide) (by decide) (by omega)
    apply Split.prev hi ha hb
    rw [show a+g+1=a+1+g by omega]
    apply ih
    have eq := he.trans e
    apply Int.eq_ediv_of_mul_eq_right (by decide : (2:ℤ)≠0)
    linear_combination (3:ℤ)^g * (odd_step ha) - (odd_step hb) + 3*eq
  | @down g n v hu _ ih =>
    obtain ⟨i,hi,ha,hb,he⟩ := choose_bit a (g+1) A B 1 0 (by decide) (by decide) (by omega)
    apply Split.prev hi ha hb
    rw [show a+(g+1)+0=a+1+g by omega]
    apply ih
    have eq := he.trans e
    apply Int.eq_ediv_of_mul_eq_right (by decide : (2:ℤ)≠0)
    linear_combination (3:ℤ)^g * (odd_step ha) - (even_step hb) + eq
  | @up g n v hu _ ih =>
    obtain ⟨i,hi,ha,hb,he⟩ := choose_bit a g A B 0 1 (by decide) (by decide) (by omega)
    apply Split.prev hi ha hb
    rw [show a+g+1=a+0+(g+1) by omega]
    apply ih
    have eq := he.trans e
    apply Int.eq_ediv_of_mul_eq_right (by decide : (2:ℤ)≠0)
    linear_combination (3:ℤ)^(g+1) * (even_step ha) - (odd_step hb) + 3*eq

/-- Different odd counts allow a common extension with equal counts and distinct states. -/
theorem affine_split {a b : ℕ} (h : a < b) (A B : ℕ) :
    Split (4*(b-a)+3) a b A B := by
  have w := Good.realize (separate (g:=b-a) (u:=3^(b-a)*(A:ℤ)-B) (by omega)) a A B rfl
  rwa [Nat.add_sub_of_le h.le] at w

/-- Apply the separation to two shortcut orbits after t steps. -/
theorem orbit_split {t x y : ℕ} (h : oddSteps t x < oddSteps t y) :
    ∃ s ≤ 4*(oddSteps t y - oddSteps t x)+3, ∃ z < 2^s,
      oddSteps (t+s) (2^t*z+x) = oddSteps (t+s) (2^t*z+y) ∧
      orbit shortcut (t+s) (2^t*z+x) ≠ orbit shortcut (t+s) (2^t*z+y) := by
  obtain ⟨s,l,z,p,w⟩ := affine_split h (orbit shortcut t x) (orbit shortcut t y)
  exact ⟨s,l,z,p,by simpa only [oddSteps_add,shortcut_orbit_add,oddSteps_affine,
    orbit_shortcut_affine] using w⟩

end ConjectureLab.Collatz.AlgebraSplit
