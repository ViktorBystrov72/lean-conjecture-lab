import ConjectureLab.CollatzReturnDigits
import ConjectureLab.CollatzHeightExamples
import ConjectureLab.CollatzRunLag

/-!
# Ordinary inverse search for the long initial runs

This standalone certificate checks individual starts and infinite
progressions with the kernel. Extrema over the sample are computed separately.
-/

namespace ConjectureLab.Collatz.Returns.LongRun

open Delays

variable {x a y b u k j n z d : ℕ}

/-- Uniform growth bound on C^j(u)+2 for j ≤ k, in units of u+2. -/
private def cap : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | k+2 => max 3 ((3*cap k+1)/2)

private theorem below (u : ℕ) (s : j ≤ k) :
    orbit step j u + 2 ≤ cap k * (u+2) := by
  induction k using Nat.strong_induction_on generalizing j with
  | ind k ih =>
    cases k with
    | zero => rw [Nat.eq_zero_of_le_zero s,orbit,cap,one_mul]
    | succ k =>
      have big : 3 ≤ cap (k+1) := by cases k <;> rw [cap]; omega
      have base := Nat.mul_le_mul_right (u+2) big
      cases j with
      | zero => rw [orbit]; omega
      | succ j =>
        cases j with
        | zero => simp only [orbit,step]; split <;> omega
        | succ j =>
          cases k with
          | zero => omega
          | succ k =>
            have lim : 3*cap k ≤ 2*cap (k+1+1) := by rw [cap]; omega
            have t := Nat.mul_le_mul_right (u+2) lim
            rw [Nat.mul_assoc,Nat.mul_assoc] at t
            have h := ih k (by omega) (j:=j) (by omega)
            rw [travel j 2]
            simp only [orbit,step]
            split_ifs <;> omega

/-- Exclude all smaller visitors simultaneously on an arithmetic progression.
If division would split the progression into residue classes, fail the check. -/
private def safe (x a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, y, b => decide (x ≤ y ∧ a ≤ b)
  | k+1, y, b =>
    if x ≤ y ∧ a ≤ b then
      if (cap (k+1)*(x+1) ≤ y ∧ cap (k+1)*a ≤ b) ∨ (y%3=0 ∧ b%3=0) then true else
      decide (b%6=0) && safe x a k (2*y) (2*b) &&
        (decide (y%6 ≠ 4) || safe x a k ((y-1)/3) (b/3))
    else false

private theorem sound (c : safe x a k y b = true) (i : ℕ)
    (l : u < x+a*i) (s : j ≤ k) : orbit step j u ≠ y+b*i := by
  induction k generalizing j y b with
  | zero =>
    rw [Nat.eq_zero_of_le_zero s,orbit]
    simp only [safe,decide_eq_true_eq] at c
    exact ne_of_lt (l.trans_le (Nat.add_le_add c.1 (Nat.mul_le_mul_right i c.2)))
  | succ k ih =>
    intro e
    rw [safe] at c
    split at c
    swap
    · contradiction
    rename_i p
    have small := l.trans_le (Nat.add_le_add p.1 (Nat.mul_le_mul_right i p.2))
    split at c
    · rename_i h
      rcases h with h|h
      · have upper := (below u s).trans (Nat.mul_le_mul_left (cap (k+1))
          (show u+2 ≤ x+1+a*i by omega))
        rw [Nat.mul_add,← Nat.mul_assoc (cap (k+1)) a] at upper
        have := upper.trans (Nat.add_le_add h.1 (Nat.mul_le_mul_right i h.2))
        omega
      have div : 3 ∣ y+b*i := Nat.dvd_add (Nat.dvd_of_mod_eq_zero h.1)
        (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h.2) _)
      have r := only_doubles div e
      exact small.not_ge (r ▸ Nat.le_mul_of_pos_left _ (Nat.two_pow_pos j))
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
    cases j with
    | zero => exact small.ne e
    | succ j =>
      rw [travel j 1] at e
      change step (orbit step j u) = _ at e
      rw [step] at e
      split at e
      · apply ih c.1.2 (by omega : j ≤ k)
        rw [Nat.mul_assoc]
        omega
      have mod6 : b*i = 6*(b/6*i) := by rw [← Nat.mul_assoc,show 6*(b/6)=b by omega]
      have mod3 : b*i = 3*(b/3*i) := by rw [← Nat.mul_assoc,show 3*(b/3)=b by omega]
      exact ih (c.2.resolve_left (by omega)) (by omega : j ≤ k) (by omega)

private def scan (x a k z d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, y, b => decide (y=z ∧ b=d)
  | n+1, y, b => safe x a k y b && decide (b%2=0) &&
      scan x a k z d n (step y) (if y%2=0 then b/2 else 3*b)

private theorem scanned (c : scan x a k z d n y b = true) (i : ℕ) :
    orbit step n (y+b*i) = z+d*i ∧
      ∀ t < n, ∀ u < x+a*i, ∀ j ≤ k, orbit step j u ≠ orbit step t (y+b*i) := by
  induction n generalizing y b with
  | zero =>
    simp only [scan,decide_eq_true_eq] at c
    simp [orbit,c.1,c.2]
  | succ n ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at c
    obtain ⟨e,h⟩ := ih c.2
    have f : step (y+b*i) = step y + (if y%2=0 then b/2 else 3*b)*i := by
      have r : b*i = 2*(b/2*i) := by rw [← Nat.mul_assoc,show 2*(b/2)=b by omega]
      rw [step,step,show (y+b*i)%2=y%2 by omega]
      split
      · omega
      rw [Nat.mul_assoc]
      omega
    refine ⟨by rwa [orbit,f],?_⟩
    intro t r u l j s
    cases t with
    | zero => exact sound c.1.1 i l s
    | succ t => rw [orbit,f]; exact h t (by omega) u l j s

/-- Exactly the first time a smaller start can visit the orbit with a
partner clock of at most 32 ordinary steps. The two clocks may differ. -/
def FirstMeeting (x i z r : ℕ) : Prop :=
  0 < z ∧ z < x ∧ r ≤ 32 ∧ orbit step i x = orbit step r z ∧
    ∀ t < i, ∀ y < x, ∀ j ≤ 32, orbit step j y ≠ orbit step t x

private def checkTrace (x drop peak : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, y => decide (y = 1)
  | n+1, i, y => decide ((i < drop → x ≤ y) ∧ y ≤ peak ∧ 1 < y) &&
      checkTrace x drop peak n (i+1) (step y)

private theorem trace {f peak i : ℕ} (c : checkTrace x f peak n i y = true) :
    orbit step n y = 1 ∧ ∀ j < n, (i+j < f → x ≤ orbit step j y) ∧
      orbit step j y ≤ peak ∧ 1 < orbit step j y := by
  induction n generalizing i y with
  | zero => simpa [checkTrace,orbit] using c
  | succ n ih =>
    simp only [checkTrace,Bool.and_eq_true,decide_eq_true_eq] at c
    obtain ⟨e,r⟩ := ih c.2
    refine ⟨e,?_⟩
    intro j l
    cases j with
    | zero => exact c.1
    | succ j => rw [orbit,show i+(j+1)=i+1+j by omega]; exact r j (by omega)

def Events (x f d p peak n : ℕ) : Prop :=
  (∀ i < f, x ≤ orbit step i x) ∧ orbit step f x = d ∧ d < x ∧
    p < n ∧ orbit step p x = peak ∧ (∀ i < n, orbit step i x ≤ peak) ∧ Arrival x n

private theorem events {f d p peak : ℕ} (c : checkTrace x f peak n 0 x = true)
    (h : f ≤ n ∧ orbit step f x = d ∧ d < x ∧ p < n ∧ orbit step p x = peak) :
    Events x f d p peak n := by
  obtain ⟨e,g⟩ := trace c
  simp only [zero_add] at g
  obtain ⟨a,b,t,l,q⟩ := h
  exact ⟨fun j u => (g j (by omega)).1 u,b,t,l,q,fun j u => (g j u).2.1,
    e,fun j u => (g j u).2.2⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def FirstDrop (x f v : ℕ) : Prop :=
  (∀ t < f, x ≤ orbit step t x) ∧ orbit step f x = v ∧ v < x

private theorem certificate {r f v w : ℕ} (i : ℕ)
    (size : 0 < u ∧ u < x ∧ b ≤ a ∧ r ≤ 32 ∧ v < x ∧ w ≤ a)
    (left : scan x a 32 z d n x a = true)
    (right : scan 0 0 0 z d r u b = true)
    (fall : scan x a 0 v w f x a = true) :
    FirstMeeting (x+a*i) n (u+b*i) r ∧ orbit step n (x+a*i) = z+d*i ∧
      FirstDrop (x+a*i) f (v+w*i) := by
  obtain ⟨p,l,h,t,g,q⟩ := size
  obtain ⟨e,c⟩ := scanned left i
  obtain ⟨s,o⟩ := scanned fall i
  refine ⟨⟨by omega,Nat.add_lt_add_of_lt_of_le l (Nat.mul_le_mul_right i h),t,
    e.trans (scanned right i).1.symm,c⟩,e,?_,s,
    Nat.add_lt_add_of_lt_of_le g (Nat.mul_le_mul_right i q)⟩
  intro j l
  exact le_of_not_gt fun less => o j l _ less 0 (le_refl _) rfl

/-- Every start in this family is 7 modulo 9. -/
theorem filtered_family (i : ℕ) :
    let n := 11964567888947214024703+2^684*3^7*i
    let m := 8661228672257528382529+4*3^437*i
    FirstMeeting n 1113 m 1 ∧
      orbit step 1113 n = 25983686016772585147588+4*3^438*i ∧
      FirstDrop n 1115 (6495921504193146286897+3^438*i) := by
  apply certificate <;> decide +kernel

theorem filtered_link (i : ℕ) :
    let n := 11964567888947214024703+2^684*3^7*i
    let m := 8661228672257528382529+4*3^437*i
    n%32 = 31 ∧ n%9 = 7 ∧ orbit step 1110 n = 4*m+1 := by
  have c : scan 0 0 0 (4*8661228672257528382529+1) (4*(4*3^437))
      1110 11964567888947214024703 (2^684*3^7) = true := by decide +kernel
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [Nat.add_mod,Nat.mul_mod (2^684*3^7),
      show 2^684*3^7%32 = 0 by decide +kernel,zero_mul]; decide
  · rw [Nat.add_mod,Nat.mul_mod (2^684*3^7),
      show 2^684*3^7%9 = 0 by decide +kernel,zero_mul]; decide
  rw [(scanned c i).1,Nat.mul_add,Nat.mul_assoc 4 (4*3^437),Nat.add_right_comm]

/-- One clock works for every target coprime to three. Both starts
visit it, 1112 steps apart on their respective ordinary clocks. -/
theorem filtered_targets (B : ℕ) :
    ∃ D ≥ 1115, ∀ y, ¬3 ∣ y → ∃ i : ℕ,
      let n := 11964567888947214024703+2^684*3^7*i
      let m := 8661228672257528382529+4*3^437*i
      B < n ∧ orbit step D n = y ∧ orbit step (D-1112) m = y := by
  let x := 11964567888947214024703
  let A := 2^684*3^7
  obtain ⟨t,d,g⟩ := UnitRuns.through_class (show 0 < A by decide +kernel) x (B+x)
  have path (y : ℕ) (q : ¬3 ∣ y) :
      ∃ i, B < x+A*i ∧ orbit step (t+d) (x+A*i) = y := by
    obtain ⟨n,l,e,_,r⟩ := g y q
    obtain ⟨i,h⟩ := (Nat.modEq_iff_dvd' (by omega : x ≤ n)).mp e.symm
    have w : x+A*i = n := by omega
    exact ⟨i,by omega,(congrArg (orbit step (t+d)) w).trans r⟩
  have late : 1115 ≤ t+d := by
    obtain ⟨i,_,r⟩ := path 1 (by decide)
    apply le_of_not_gt
    intro early
    have l : x+A*i ≤ orbit step (t+d) (x+A*i) := (filtered_family i).2.2.1 _ early
    rw [r] at l
    unfold x at l
    omega
  refine ⟨t+d,late,fun y q => ?_⟩
  obtain ⟨i,b,r⟩ := path y q
  refine ⟨i,b,r,?_⟩
  let j := t+d-1113
  have w : orbit step 1113 (x+A*i) =
      orbit step 1 (8661228672257528382529+4*3^437*i) := (filtered_family i).1.2.2.2.1
  rw [show t+d = 1113+j by unfold j; omega,travel,w] at r
  rw [show t+d-1112 = 1+j by unfold j; omega,travel]
  exact r

theorem filtered_arrivals (B : ℕ) :
    ∃ i : ℕ, let n := 11964567888947214024703+2^684*3^7*i
             B < n ∧ ReachesOne step n := by
  obtain ⟨D,_,h⟩ := filtered_targets B
  obtain ⟨i,b,e,_⟩ := h 1 (by decide)
  exact ⟨i,b,D,e⟩

/-- Restricting Collatz to any upper tail of this one family
retains the full conjecture. -/
theorem filtered_iff (B : ℕ) :
    CollatzConjecture ↔ ∀ i : ℕ, let n := 11964567888947214024703+2^684*3^7*i
                                 B < n → ReachesOne step n := by
  refine ⟨fun c i b => c _ (by omega),?_⟩
  intro all
  apply (Progressions.sufficient (by decide : 0 < 6) 1).mpr
  intro y _ e
  obtain ⟨D,_,h⟩ := filtered_targets B
  obtain ⟨i,b,r,_⟩ := h y (by unfold Nat.ModEq at e; omega)
  obtain ⟨j,s,_⟩ := Periods.contract_to_odd (by unfold Nat.ModEq at e; omega : y%2=1) D _ r
  exact reachesOne_of_shortcut_meeting
    (show orbit shortcut 0 y = orbit shortcut j _ from s.symm) (all i b)

theorem filtered :
    FirstMeeting 11964567888947214024703 1113 8661228672257528382529 1 := by
  simpa only [Nat.mul_zero,Nat.add_zero] using (filtered_family 0).1

theorem filtered_trace :
    Events 11964567888947214024703 1115 6495921504193146286897
      446 2788738391203011071741146902936222436 1454 := by
  apply events <;> decide +kernel

theorem filtered_shape :
    let x := 11964567888947214024703
    2^71 ≤ x ∧ x < 2^75 ∧ x%32 = 31 ∧ x%9 = 7 ∧
      x+1 = 42506684*2^48 ∧ orbit step 1110 x = 4*8661228672257528382529+1 ∧
      orbit step 1113 x = 25983686016772585147588 := by decide +kernel

/-- The record over the whole sample is a multiple of three. -/
theorem longest_family (i : ℕ) :
    let n := 34109624066557050093567+2^685*3^9*i
    let m := 18519134374972291717767+2*3^440*i
    FirstMeeting n 1116 m 1 ∧
      orbit step 1116 n = 55557403124916875153302+2*3^441*i ∧
      FirstDrop n 1117 (27778701562458437576651+3^441*i) := by
  apply certificate <;> decide +kernel

theorem longest :
    FirstMeeting 34109624066557050093567 1116 18519134374972291717767 1 := by
  simpa only [Nat.mul_zero,Nat.add_zero] using (longest_family 0).1

theorem longest_trace :
    Events 34109624066557050093567 1117 27778701562458437576651
      321 11621766034485583199045572575448168 1745 := by
  apply events <;> decide +kernel

/-- The clock of the first meeting is independent of the eventual arrival time. -/
theorem late_arrival_family (i : ℕ) :
    let n := 26645914520182146990079+2^454*3^7*i
    let m := 10929497364041410908577+2*3^292*i
    FirstMeeting n 739 m 1 ∧
      orbit step 739 n = 32788492092124232725732+2*3^293*i ∧
      FirstDrop n 740 (16394246046062116362866+3^293*i) := by
  apply certificate <;> decide +kernel

theorem late_arrival :
    FirstMeeting 26645914520182146990079 739 10929497364041410908577 1 := by
  simpa only [Nat.mul_zero,Nat.add_zero] using (late_arrival_family 0).1

theorem arrival_trace :
    Events 26645914520182146990079 740 16394246046062116362866
      215 255094796259089891416310494911856 2060 := by
  apply events <;> decide +kernel

/-- An immediate meeting despite a long delay before the first descent. -/
theorem late_descent_family (i : ℕ) :
    let n := 37420834612511261065215+2^707*3^8*i
    let m := 35042464237047582378399+2^718*3*i
    FirstMeeting n 1 m 19 ∧
      orbit step 1 n = 112262503837533783195646+2^707*3^9*i ∧
      FirstDrop n 1153 (34752507045688247530270+3^454*i) := by
  apply certificate <;> decide +kernel

theorem late_descent :
    FirstMeeting 37420834612511261065215 1 35042464237047582378399 19 := by
  simpa only [Nat.mul_zero,Nat.add_zero] using (late_descent_family 0).1

theorem descent_trace :
    Events 37420834612511261065215 1153 34752507045688247530270
      112 45297342775692007552789586760256 1970 := by
  apply events <;> decide +kernel

#print axioms filtered_family
#print axioms filtered_link
#print axioms filtered_targets
#print axioms filtered_arrivals
#print axioms filtered_iff
#print axioms longest_family
#print axioms late_arrival_family
#print axioms late_descent_family
#print axioms filtered
#print axioms filtered_trace
#print axioms filtered_shape
#print axioms longest
#print axioms longest_trace
#print axioms late_arrival
#print axioms arrival_trace
#print axioms late_descent
#print axioms descent_trace

end ConjectureLab.Collatz.Returns.LongRun
