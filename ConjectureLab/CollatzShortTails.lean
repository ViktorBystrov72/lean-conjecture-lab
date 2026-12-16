module

public import ConjectureLab.CollatzShortClasses
public import ConjectureLab.CollatzDelayInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# First arrivals one odd input beyond a short path

Every prescribed short path above one has arbitrarily large translates
which reach one with the least possible number of additional odd inputs.
The same ordinary first-visit time holds for both neighbours in a losing
progression. No assumption about a verified initial interval is needed.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Histories

open Partners Frontier Savings DyadicMin Delays

variable {x y z d t r j s : ℕ}

theorem Short.above_one (p : Short d t x z) (h : 1 < x) : 1 < z := by
  induction p with
  | start => exact h
  | last _ g e _ ih =>
    have := ih h
    rcases g with rfl|rfl <;> norm_num at e <;> omega

/-- A nontrivial odd part at depth d rules out every earlier power of two. -/
private theorem no_earlier (a : orbit grow d y = 2^t*z)
    (o : ¬2 ∣ z) (h : 1 < z) (l : j ≤ d) (s : ℕ) : orbit grow j y ≠ 2^s := by
  intro hit
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [grow_add,hit,grow_powers] at a
  obtain ⟨k,e⟩ := cancel_power a.symm
  exact bare (by omega) h k e

/-- A first arrival after a nontrivial short prefix needs an extra odd input. -/
theorem Short.more (p : Short d t x z) (h : 1 < x) (c : Clock x s j) : d < j :=
  lt_of_not_ge fun l => no_earlier (image_of_path p.spec.2.2) p.spec.2.1
    (p.above_one h) l s c.hit

private theorem finish (a : orbit grow d y = 2^t*z)
    (o : ¬2 ∣ z) (h : 1 < z) (e : 3*z+1 = 2^r) : Clock y (t+r) (d+1) := by
  refine ⟨?_,?_,fun _ l => no_earlier a o h (Nat.le_of_lt_succ l)⟩
  · by_contra! l
    rw [show y=0 by omega,zero_image] at a
    exact (Nat.mul_pos (Nat.two_pow_pos _) (by omega : 0 < z)).ne a
  rw [grow_add,a,grow_scale,pow_add]
  change 2^t * grow z = _
  rw [grow_odd (by omega),e]

/-- The number of final halvings can be chosen in a single arithmetic
progression for any target prime to three. The translate index can
exceed any prescribed bound. -/
theorem terminal_gaps (d z : ℕ) (o : ¬2 ∣ z) (u : ¬3 ∣ y) (B : ℕ) :
    ∃ R > 0, ∀ w : ℕ, ∃ i > B,
      3*(3^d*(2*i)+z)+1 = 2^(R+period d*w)*y := by
  let L := 3*(3^d*(2*B)+z)+1
  obtain ⟨k,_,c⟩ := Frontier.visit d L u (by omega : ¬3 ∣ 3*z+1)
  refine ⟨L+k,by unfold L; omega,fun w => ?_⟩
  let r := L+k+period d*w
  have high : L < 2^r*y := by
    exact (show L ≤ r by unfold r; omega).trans_lt
      (Nat.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
  have e : 2^r*y ≡ 3*z+1 [MOD 3^(d+1)] := by
    rw [show r=L+k+period d*w by rfl,pow_add 2 (L+k),pow_mul]
    have h := (((power_returns d).pow w).mul_left (2^(L+k))).mul_right y
    rw [one_pow,mul_one] at h
    exact h.trans c
  have lb : 3*z+1 ≤ 2^r*y := by unfold L at high; omega
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' lb).mp e.symm
  have eq : 2^r*y = 3*z+1+3^(d+1)*q := by omega
  have ev : 2 ∣ 2^r*y := dvd_mul_of_dvd_left
    (dvd_pow_self _ (by unfold r L; omega)) _
  have odd : ¬2 ∣ 3^(d+1) := fun a => by
    have := Nat.prime_two.dvd_of_dvd_pow a
    omega
  obtain ⟨i,rfl⟩ := (Nat.prime_two.dvd_mul.mp
    (by omega : 2 ∣ 3^(d+1)*q)).resolve_left odd
  have ans : 3*(3^d*(2*i)+z)+1 = 2^r*y := by rw [eq,pow_succ]; ring
  refine ⟨i,?_,ans⟩
  by_contra! l
  have := Nat.mul_le_mul_left (3^d) (Nat.mul_le_mul_left 2 l)
  unfold L at high
  omega

/-- All translates of a losing short path that end one odd input later
have a simultaneous first visit, with the two clocks shown explicitly. -/
theorem Short.finish_pair (p : Short 20 t x z) (b : Drop 20 x)
    (e : 3*z+1 = 2^r) : Clock x (t+r) 21 ∧ Clock (x-1) (t+r) 21 := by
  have a := p.twenty_iff.mp b
  obtain ⟨w,o,eq⟩ := a.odd_part
  have h := p.above_one (by omega)
  have q := image_of_path p.spec.2.2
  exact ⟨finish q p.spec.2.1 h e,finish (a.collision.trans q) p.spec.2.1 h e⟩

theorem Short.shift_drop (p : Short 20 t x z) (b : Drop 20 x) (i : ℕ) :
    Drop 20 (2^(t+1)*i+x) := by
  have a := p.twenty_iff.mp b
  obtain ⟨w,o,eq⟩ := a.odd_part
  have prev : Path t 20 (x-1) z :=
    path_to_odd (by omega) (a.collision.trans (image_of_path p.spec.2.2)) p.spec.2.1
  have f := translate prev (2*i)
  rw [← mul_assoc,← pow_succ] at f
  exact (p.shift i).drop f (Nat.mul_lt_mul_of_pos_left (by omega) (by positivity))

/-- The progression of first-visit times is unbounded. Each pair has
exactly 21 odd inputs before its first visit, including the shared last one. -/
theorem Short.terminating_pairs (p : Short 20 t x z) (b : Drop 20 x) (B : ℕ) :
    ∃ R > 0, ∀ w : ℕ, ∃ i > B,
      let n := 2^(t+1)*i+x
      let u := t+(R+period 20*w)
      Short 20 t n (3^20*(2*i)+z) ∧ Drop 20 n ∧
      Clock n u 21 ∧ Clock (n-1) u 21 := by
  obtain ⟨R,h,all⟩ := terminal_gaps 20 z p.spec.2.1 (by decide : ¬3 ∣ 1) B
  refine ⟨R,h,fun w => ?_⟩
  obtain ⟨i,l,e⟩ := all w
  rw [mul_one] at e
  have a := p.shift i
  have c := p.shift_drop b i
  exact ⟨i,l,a,c,a.finish_pair c e⟩

/-- Prescribe the common endpoint after just one more odd input.
The final gap need not be short. -/
theorem Short.target_pair (p : Short 20 t x z) (b : Drop 20 x)
    (u : ¬3 ∣ y) (B : ℕ) :
    ∃ i > B, ∃ r > 0,
      let n := 2^(t+1)*i+x
      Path (t+r) 21 n y ∧ Path (t+r) 21 (n-1) y := by
  obtain ⟨R,h,all⟩ := terminal_gaps 20 z p.spec.2.1 u B
  obtain ⟨i,l,e⟩ := all 0
  rw [mul_zero,add_zero] at e
  have a := p.shift i
  have q := a.spec.2.2
  have c := a.twenty_iff.mp (p.shift_drop b i)
  obtain ⟨_,o,f⟩ := c.odd_part
  have prev : Path t 20 (2^(t+1)*i+x-1) (3^20*(2*i)+z) :=
    path_to_odd (by omega) (c.collision.trans (image_of_path q)) a.spec.2.1
  exact ⟨i,l,R,h,q.join (gap_path h e),prev.join (gap_path h e)⟩

/-- Even on an arbitrarily late tail of any one losing progression,
convergence of every member is equivalent to the full conjecture. -/
theorem Short.tail_iff (p : Short 20 t x z) (b : Drop 20 x) (B : ℕ) :
    CollatzConjecture ↔ ∀ i > B, ReachesOne step (2^(t+1)*i+x) := by
  refine ⟨fun c i _ => c _ (by have := p.spec.1; omega),?_⟩
  intro all n hn
  obtain ⟨s,hs⟩ := odd_clock hn 1
  obtain ⟨i,l,r,_,a,_⟩ := p.target_pair b (unit_target (by omega : 0 < oddSteps s n)) B
  exact reachesOne_of_shortcut_meeting a.1.symm (all i l)

end ConjectureLab.Collatz.Histories
