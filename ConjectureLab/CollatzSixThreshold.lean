module

public import ConjectureLab.CollatzSixClock

/-!
# Sharp deterministic thresholds for six and seven starts

After t ≥ 5 steps the remaining six-point exceptions form just one
binary progression. One extra start removes the delay completely.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Six

open Partners Delays

variable {x t y z i d : ℕ}

theorem separate_iff (p : 8 ≤ x) : Separate x t ↔ t < date x := by
  have a := exact_date p
  refine ⟨fun h => ?_, a.2 t⟩
  obtain ⟨y,z,⟨l,m,r,_⟩,h'⟩ := a.1
  exact lt_of_not_ge fun le => (h.before le) y z l m r h'.1

theorem waiting (p : 8 ≤ x) (s : 5 ≤ t) :
    Separate x t ↔ 2^(t-1) ∣ x+3 := by
  rw [separate_iff p,date,Nat.prime_two.pow_dvd_iff_le_factorization (by omega)]
  have e : 4 ≤ (x+3).factorization 2 ↔ x%16=13 := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization (by omega)]
    omega
  split_ifs <;> omega

theorem unbounded (t : ℕ) : ∃ x, 8 ≤ x ∧ Separate x t := by
  let x := 2^(t+4)-3
  have h : 2^4 ≤ 2^(t+4) := Nat.pow_le_pow_right (by decide) (by omega)
  have p : 8 ≤ x := by unfold x; omega
  refine ⟨x,p,Separate.before (t:=t+5) ?_ (by omega)⟩
  rw [waiting p (by omega)]
  unfold x
  rw [Nat.sub_add_cancel (by omega)]
  exact dvd_refl _

theorem seven (p : 8 ≤ x) :
    ∃ y z t, x ≤ y ∧ y < z ∧ z ≤ x+6 ∧ z ≤ y+2 ∧ t ≤ 4 ∧ Joined t y z := by
  have short : date x ≤ 4 ∨ date (x+1) ≤ 4 := by unfold date; split_ifs <;> omega
  rcases short with h|h
  · obtain ⟨y,z,⟨l,m,r,s⟩,q⟩ := (exact_date p).1
    exact ⟨y,z,_,l,m,by omega,s,h,q⟩
  obtain ⟨y,z,⟨l,m,r,s⟩,q⟩ := (exact_date (show 8 ≤ x+1 by omega)).1
  exact ⟨y,z,_,by omega,m,by omega,s,h,q⟩

/-- An interval of six below the threshold has six different ordinary
first-visit times. The witness specifies the dates of the visits to four. -/
private def times (i : ℕ) : ℕ :=
  match i with
  | 0 => 9
  | 1 => 1
  | 2 => 11
  | 3 => 3
  | 4 => 8
  | _ => 5

private def second (i : ℕ) : ℕ :=
  match i with
  | 0 => 9
  | 1 => 6
  | 2 => 14
  | 3 => 6
  | 4 => 68
  | _ => 11

private def elapsed (x k : ℕ) := k+2+oddSteps k x

private theorem elapsed_eq {k : ℕ} (p : 0 < x) (h : orbit shortcut k x=4)
    (a : Arrival x d) : d=elapsed x k := by
  have c := from_four p (show Path k (oddSteps k x) x 4 from ⟨h,rfl⟩)
  obtain ⟨u,w,g,e⟩ := (first_iff p).mp a
  obtain ⟨rfl,rfl⟩ := c.unique g
  exact e

theorem threshold_sharp (p : 7 ≤ y) (q : y < z) (r : z ≤ 12)
    (a : Arrival y d) (b : Arrival z d) : False := by
  have f : ∀ i : Fin 6, orbit shortcut (times i) (7+i.val)=4 := by decide +kernel
  have g : ∀ i j : Fin 6, i < j →
      elapsed (7+i.val) (times i) ≠ elapsed (7+j.val) (times j) := by decide +kernel
  let i : Fin 6 := ⟨y-7,by omega⟩
  let j : Fin 6 := ⟨z-7,by omega⟩
  have u : 7+i.val=y := by change 7+(y-7)=y; omega
  have v : 7+j.val=z := by change 7+(z-7)=z; omega
  exact g i j (by change y-7 < z-7; omega)
    ((elapsed_eq (by omega) (f i) (u.symm ▸ a)).symm.trans
      (elapsed_eq (by omega) (f j) (v.symm ▸ b)))

theorem distance_sharp (p : 23 ≤ y) (q : y < 28)
    (a : Arrival y d) (b : Arrival (y+1) d) : False := by
  have f : ∀ i : Fin 6, orbit shortcut (second i) (23+i.val)=4 := by decide +kernel
  have g : ∀ i j : Fin 6, i.val+1=j.val →
      elapsed (23+i.val) (second i) ≠ elapsed (23+j.val) (second j) := by decide +kernel
  let i : Fin 6 := ⟨y-23,by omega⟩
  let j : Fin 6 := ⟨y+1-23,by omega⟩
  have u : 23+i.val=y := by change 23+(y-23)=y; omega
  have v : 23+j.val=y+1 := by change 23+(y+1-23)=y+1; omega
  exact g i j (by omega)
    ((elapsed_eq (by omega) (f i) (u.symm ▸ a)).symm.trans
      (elapsed_eq (by omega) (f j) (v.symm ▸ b)))

end ConjectureLab.Collatz.Six
