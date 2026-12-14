module

public import ConjectureLab.CollatzArrival
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Many inverse paths with prescribed time and odd count

At a target prime to three there are two ways to reach a new odd unit in
at most six inverse steps. Reserving the remaining time for initial powers
of two turns the paths into distinct starts with one common pair of labels.
-/

@[expose] public section
namespace ConjectureLab.Collatz
namespace Partners
open Finset

variable {t k d v x y : ℕ}

/-- A path of exactly t shortcut steps with d odd inputs. -/
def Path (t d x v : ℕ) : Prop :=
  orbit shortcut t x = v ∧ oddSteps t x = d

theorem Path.join {r b z : ℕ} (p : Path t d x y) (q : Path r b y z) :
    Path (t+r) (d+b) x z := by
  unfold Path
  rw [shortcut_orbit_add, oddSteps_add, p.1, p.2, q.1, q.2]
  exact ⟨rfl, rfl⟩

theorem halves (t v : ℕ) : Path t 0 (2^t*v) v := by
  induction t with
  | zero => simp [Path, orbit, oddSteps]
  | succ t ih =>
    rw [Nat.pow_succ', Nat.mul_assoc]
    have h (n : ℕ) : shortcut (2*n) = n := by simp [shortcut]
    simp only [Path, orbit, oddSteps, h, Nat.mul_mod_right, ↓reduceIte, Nat.add_zero]
    exact ih

theorem Path.pad (p : Path t d x y) (k : ℕ) :
    Path (k+t) d (2^k*x) y := by
  simpa using (halves k x).join p

private theorem unit_pow (u : ¬3 ∣ v) (k : ℕ) : ¬3 ∣ 2^k*v := by
  induction k with
  | zero => simpa using u
  | succ k ih =>
    rw [Nat.pow_succ', Nat.mul_assoc]
    omega

theorem unit_target (h : 0 < oddSteps t x) : ¬3 ∣ orbit shortcut t x := by
  induction t generalizing x with
  | zero => simp [oddSteps] at h
  | succ t ih =>
    rw [shortcut_orbit_add t 1]
    rw [oddSteps_add t 1] at h
    let z := orbit shortcut t x
    change ¬3 ∣ shortcut z
    change 0 < oddSteps t x + oddSteps 1 z at h
    by_cases e : z % 2 = 0
    · have u : ¬3 ∣ z := ih (by simpa [oddSteps,e] using h)
      simp only [shortcut,e,↓reduceIte]
      omega
    · simp only [shortcut,e,↓reduceIte]
      omega

private theorem gap {e : ℕ} (pos : 0 < e)
    (eq : 3*y+1 = 2^e*v) : Path e 1 y v ∧ y % 2 = 1 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [Nat.pow_succ', Nat.mul_assoc] at eq
  have h : y % 2 = 1 := by omega
  have p : Path 1 1 y (2^i*v) := by
    simp [Path, orbit, shortcut, oddSteps, h, eq]
  have q := p.join (halves i v)
  rw [Nat.one_add, Nat.add_zero] at q
  exact ⟨q, h⟩

private theorem branches (u : ¬3 ∣ v) :
    ∃ e f y z : ℕ, 0 < e ∧ e ≤ 4 ∧ e < f ∧ f ≤ 6 ∧ ¬3 ∣ y ∧ ¬3 ∣ z ∧
      3*y+1 = 2^e*v ∧ 3*z+1 = 2^f*v := by
  have root : ∃ j a : ℕ, 0 < j ∧ j ≤ 2 ∧ 3*a+1 = 2^j*v := by
    by_cases h : v % 3 = 1
    · exact ⟨2,4*v/3,by decide,by decide,by rw [show 2^2 = 4 by rfl]; omega⟩
    · exact ⟨1,2*v/3,by decide,by decide,by rw [pow_one]; omega⟩
  obtain ⟨j,a,pos,le,h⟩ := root
  have h' : 3*(4*a+1)+1 = 2^(j+2)*v := by
    rw [pow_add, mul_right_comm, ← h]
    ring
  have h'' : 3*(4*(4*a+1)+1)+1 = 2^(j+2+2)*v := by
    rw [pow_add, mul_right_comm, ← h']
    ring
  by_cases ha : 3 ∣ a
  · exact ⟨j+2,j+2+2,4*a+1,4*(4*a+1)+1,by omega,by omega,by omega,by omega,
      by omega,by omega,h',h''⟩
  by_cases hb : 3 ∣ 4*a+1
  · exact ⟨j,j+2+2,a,4*(4*a+1)+1,pos,by omega,by omega,by omega,ha,by omega,h,h''⟩
  exact ⟨j,j+2,a,4*a+1,pos,by omega,by omega,by omega,ha,hb,h,h'⟩

private theorem different {i j z : ℕ} (lt : i < j) (p : Path i d x y)
    (q : Path j d x z) (h : y % 2 = 1) : False := by
  have more := q.2
  rw [show j = i + ((j-i-1)+1) by omega, oddSteps_add, p.1, p.2, oddSteps] at more
  simp [h] at more


/-- Each of the first b inverse choices doubles the number of starts.
At the other d-b choices one can always use a gap of at most four. -/
theorem inverse_tree {b : ℕ} (u : ¬3 ∣ v) (count : b ≤ d)
    (budget : 4*d + 2*b ≤ k) :
    ∃ S : Finset ℕ, S.card = 2^b ∧ ∀ x ∈ S, ¬3 ∣ x ∧ Path k d x v := by
  induction d generalizing v k b with
  | zero =>
    obtain rfl : b = 0 := by omega
    exact ⟨{2^k*v},by simp,by simpa using And.intro (unit_pow u k) (halves k v)⟩
  | succ d ih =>
    obtain ⟨e,f,y,z,he,small,lt,le,uy,uz,hy,hz⟩ := branches u
    obtain ⟨pe,_⟩ := gap he hy
    obtain ⟨A,ca,pa⟩ := ih (k := k-e) (b := b-1) uy (by omega) (by omega)
    have left : ∀ x ∈ A, ¬3 ∣ x ∧ Path k (d+1) x v := by
      intro x a
      exact ⟨(pa _ a).1,by
        simpa only [Nat.sub_add_cancel (by omega : e ≤ k)] using ((pa _ a).2.join pe)⟩
    cases b with
    | zero => exact ⟨A,ca,left⟩
    | succ b =>
      obtain ⟨pf,odd⟩ := gap (he.trans lt) hz
      obtain ⟨B,cb,pb⟩ := ih (k := k-f) (b := b) uz (by omega) (by omega)
      have disj : Disjoint A B := disjoint_left.mpr fun _ xa xb =>
        different (by omega : k-f < k-e) (pb _ xb).2 (pa _ xa).2 odd
      refine ⟨A ∪ B, ?_, ?_⟩
      · rw [card_union_of_disjoint disj,ca,cb,Nat.succ_sub_one,pow_succ,Nat.mul_two]
      · intro x hx
        rcases mem_union.mp hx with a | b'
        · exact left x a
        · exact ⟨(pb _ b').1,by
            simpa only [Nat.sub_add_cancel (by omega : f ≤ k)] using ((pb _ b').2.join pf)⟩

end Partners
end ConjectureLab.Collatz
