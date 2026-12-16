module

public import ConjectureLab.CollatzRunLag
public import ConjectureLab.CollatzReturnObstruction

/-!
# Comparing the start to x+1-2^h after a run of odd shortcuts

The test uses at most b binary digits beyond the run. The smaller
visitor can omit h initial halvings. This gives an obstruction with
a verified floor, also at every later member of a failing orbit.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns

variable {x y w b q s h H : ℕ}

/-- A shortcut collision with exactly h additional odd inputs on
the smaller path. -/
def RunMatch (h b w : ℕ) : Prop :=
  oddSteps b (w-1) = oddSteps b (3^h*w-1)+h ∧
    orbit shortcut b (w-1) = orbit shortcut b (3^h*w-1)

theorem RunMatch.shift (f : RunMatch h b w) (p : 0 < w) (j : ℕ) :
    RunMatch h b (2^b*j+w) := by
  have t : 0 < 3^h*w := Nat.mul_pos (Nat.pow_pos (by decide)) p
  unfold RunMatch
  rw [Nat.mul_add,Nat.mul_left_comm (3^h),Nat.add_sub_assoc p,Nat.add_sub_assoc t,
    oddSteps_affine,oddSteps_affine,orbit_shortcut_affine,orbit_shortcut_affine,
    f.1,f.2,pow_add,Nat.mul_assoc]
  exact ⟨rfl,rfl⟩

theorem RunMatch.lift (p : 0 < w%2^b) (f : RunMatch h b (w%2^b)) :
    RunMatch h b w := by
  have t := f.shift p (w / 2^b)
  rwa [Nat.add_comm,Nat.mod_add_div] at t

private theorem endpoint (e : x+1 = 2^s*q) :
    orbit shortcut s x = 3^s*q-1 ∧ oddSteps s x = s := by
  have r : 2^s ∣ x+1 := ⟨q,e⟩
  have t := shortcut_odd_run r
  rw [e,Nat.mul_left_comm (3^s)] at t
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos s) t
  exact ⟨by omega,oddSteps_run r⟩

private theorem positive (f : RunMatch h b (3^s*q)) (p : 0 < h) (o : 0 < q) :
    0 < 2^s*q-1 := by
  cases s with
  | zero =>
    rw [pow_zero,one_mul] at f ⊢
    by_contra! l
    rw [show q=1 by omega] at f
    have z (i : ℕ) : oddSteps i 0 = 0 := by
      induction i with
      | zero => rfl
      | succ i ih => simp [oddSteps,show shortcut 0 = 0 by rfl,ih]
    have t := f.1
    rw [Nat.sub_self,z] at t
    omega
  | succ s =>
    have := (Nat.one_lt_pow (by omega : s+1 ≠ 0) (by decide : 1 < 2)).trans_le
      (Nat.le_mul_of_pos_right _ o)
    omega

/-- The same target after two shortcut prefixes gives a simultaneous
ordinary meeting of x with x+1-2^h, or a shorter meeting with (x+1)/2^h-1. -/
theorem RunMatch.meet (f : RunMatch h b (3^s*q)) (p : 0 < h) (o : 0 < q)
    (e : x+1 = 2^(s+h)*q) :
    ∃ y, 0 < y ∧ x+1 = 2^h*(y+1) ∧
      orbit shortcut (s+h+b) x = orbit shortcut (s+b) y ∧
      ∃ t ≤ 2*(s+h)+2*b, orbit step t x = orbit step t (x+1-2^h) ∧
        orbit step t x = orbit step (t-h) y := by
  let y := 2^s*q-1
  have a : 0 < y := positive f p o
  have ey : y+1 = 2^s*q := Nat.sub_add_cancel (by unfold y at a; omega)
  have ex : x+1 = 2^h*(y+1) := by rw [ey,e,pow_add,Nat.mul_comm (2^s),Nat.mul_assoc]
  obtain ⟨rx,cx⟩ := endpoint e
  obtain ⟨ry,cy⟩ := endpoint ey
  rw [pow_add,Nat.mul_comm (3^s),Nat.mul_assoc] at rx
  have hit : orbit shortcut (s+h+b) x = orbit shortcut (s+b) y := by
    rw [shortcut_orbit_add,shortcut_orbit_add s b,rx,ry,f.2]
  have count : oddSteps (s+h+b) x = oddSteps (s+b) y := by
    rw [oddSteps_add,oddSteps_add s b,rx,ry,cx,cy,f.1]
    omega
  let t := s+h+b+oddSteps (s+h+b) x
  have bound : t ≤ 2*(s+h)+2*b := by have := oddSteps_le (s+h+b) x; unfold t; omega
  have short : orbit step t x = orbit step (t-h) y := by
    have l : t-h = s+b+oddSteps (s+b) y := by unfold t; omega
    unfold t at *
    rw [l,Periods.expand,Periods.expand,hit]
  refine ⟨y,a,ex,hit,t,bound,?_,short⟩
  have start : x+1-2^h = 2^h*y := by rw [ex,Nat.mul_add,Nat.mul_one,Nat.add_sub_cancel]
  have divs (k : ℕ) : orbit step k (2^k*y) = y := by
    induction k with
    | zero => simp [orbit]
    | succ k ih =>
      rw [pow_succ',Nat.mul_assoc,orbit,step,ite_eq_left (by omega),
        Nat.mul_div_cancel_left _ (by decide : 0 < 2),ih]
  rw [short,start]
  have w : orbit step t (2^h*y) = orbit step (t-h) y := by
    conv => lhs; rw [show t=h+(t-h) by unfold t; omega,travel,divs]
  exact w.symm

theorem Verified.no_run_match (v : Verified H) (miss : ¬ReachesOne step x)
    (p : 0 < h) (o : 0 < q) (e : x+1 = 2^(s+h)*q) (l : x < 2^h*H) :
    ¬RunMatch h b (3^s*q) := by
  intro f
  obtain ⟨y,a,ex,hit,_⟩ := f.meet p o e
  have z := Nat.le_of_mul_le_mul_left (show 2^h*(y+1) ≤ 2^h*H by omega)
    (Nat.two_pow_pos _)
  exact miss (reachesOne_of_shortcut_meeting hit (v y a (by omega)))

/-- A checked small representative excludes all its lifts. The residue
on the left depends on the full length of the run, not on the shift. -/
theorem Verified.excluded (v : Verified H) (miss : ¬ReachesOne step x)
    (p : 0 < h) (o : 0 < q) (e : x+1 = 2^(s+h)*q) (l : x < 2^h*H)
    (pw : 0 < w) (small : w < 2^b) (f : RunMatch h b w) :
    (3^(s+h)*q) % 2^b ≠ (3^h*w) % 2^b := by
  intro eq
  rw [pow_add,Nat.mul_comm (3^s),Nat.mul_assoc] at eq
  have cop : Nat.Coprime (2^b) (3^h) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  have a : 3^s*q ≡ w [MOD 2^b] := Nat.ModEq.cancel_left_of_coprime cop eq
  unfold Nat.ModEq at a
  rw [Nat.mod_eq_of_lt small] at a
  apply v.no_run_match (b:=b) miss p o e l
  apply RunMatch.lift <;> rwa [a]

private theorem two : RunMatch 2 8 147 := by unfold RunMatch; decide +kernel
private theorem four : RunMatch 4 14 2431 := by unfold RunMatch; decide +kernel
private theorem six : RunMatch 6 18 169375 := by unfold RunMatch; decide +kernel
private theorem seven : RunMatch 7 19 112915 := by unfold RunMatch; decide +kernel

theorem Verified.fourfold (v : Verified H) (f : ¬ReachesOne step x)
    (e : x+1 = 2^(s+2)*q) (l : x < 4*H) :
    (3^(s+2)*q)%256 ≠ 43 :=
  v.excluded (s:=s) (q:=q) (w:=147) (b:=8) (h:=2) f (by decide)
    (by by_contra! a; simp [show q=0 by omega] at e)
    e l (by decide) (by decide) two

theorem Verified.sixteenfold (v : Verified H) (f : ¬ReachesOne step x)
    (e : x+1 = 2^(s+4)*q) (l : x < 16*H) :
    (3^(s+4)*q)%16384 ≠ 303 :=
  v.excluded (s:=s) (q:=q) (w:=2431) (b:=14) (h:=4) f (by decide)
    (by by_contra! a; simp [show q=0 by omega] at e)
    e l (by decide) (by decide) four

theorem Verified.sixty_fourfold (v : Verified H) (f : ¬ReachesOne step x)
    (e : x+1 = 2^(s+6)*q) (l : x < 64*H) :
    (3^(s+6)*q)%262144 ≠ 4551 :=
  v.excluded (s:=s) (q:=q) (w:=169375) (b:=18) (h:=6) f (by decide)
    (by by_contra! a; simp [show q=0 by omega] at e)
    e l (by decide) (by decide) six

theorem Verified.shift_seven (v : Verified H) (f : ¬ReachesOne step x)
    (e : x+1 = 2^(s+7)*q) (l : x < 128*H) :
    (3^(s+7)*q)%524288 ≠ 5457 :=
  v.excluded (s:=s) (q:=q) (w:=112915) (b:=19) (h:=7) f (by decide)
    (by by_contra! a; simp [show q=0 by omega] at e)
    e l (by decide) (by decide) seven

end ConjectureLab.Collatz.Returns
