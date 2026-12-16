module

public import ConjectureLab.CollatzHalfCuts
public import ConjectureLab.CollatzHalfArithmetic

/-!
# Two pairs of opposite matching blocks are impossible

Orient the long prefix first. The paired affine recurrences provide the
three exact equations, and the half-lap comparison bounds both errors.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Half

variable {Y T : ℕ → ℕ} {n F i a b k : ℕ}

private theorem value_le {x y : ℕ} (l : Nat.log 2 x < Nat.log 2 y) : x ≤ y :=
  le_of_not_gt fun g => l.not_ge (Nat.log_mono_right g.le)

variable (c : Circuit Y T n F)
include c

theorem Cuts.no_long (w : Cuts T n i a b) (v : Prefix Y i a k)
    (long : 8600000000 ≤ k) : False := by
  have ab := w.length
  have one := clock_add c.toRun i a b
  have two := clock_add c.toRun (i+a) b a
  have three := clock_add c.toRun (i+n) a b
  rw [ab] at one three
  rw [show b+a = n by omega,show i+a+b = i+n by omega] at two
  have sum := c.half_sum i
  rw [one,three] at sum
  have l := c.half_bits i
  have u := c.half_bits (i+a)
  rw [one] at l
  rw [two,show i+a+n = i+n+a by omega] at u
  obtain ⟨xy,tz,ba,tt,qc,j,bl,br,bs⟩ :=
    separation (A:=base T i (i+n) a) (B:=base T (i+a) (i+n+a) b)
      c.length c.half ab sum (min_le_left _ _) (min_le_right _ _)
      (clock_min c.toRun _ _) (base_min c.toRun _ _ _) long
      (v.expense c.toRun w.first (by omega)) (w.first.height c.toRun)
      (w.next.height c.toRun) l u (c.complementary i a (by omega))
  obtain ⟨h,_,_,e₁⟩ := w.first.factor c.toRun (value_le xy)
  obtain ⟨g,odd,e₃,e₂⟩ := w.next.factor c.toRun (value_le tz)
  have B : base T (i+a) (i+n+a) b = clock T (i+a) b := min_eq_left tt.le
  rw [B,show i+a+b = i+n by omega,show i+n+a+b = i+n+n by omega,c.values,
    Nat.sub_self,pow_zero,one_mul] at e₂
  rw [B] at e₃
  have upper := c.upper i
  have lower := c.lower (i+a)
  rw [one] at upper
  rw [two,show i+a+n = i+n+a by omega] at lower
  apply no_defect ba qc odd e₁ e₂ e₃ (scaled_left bl upper) (scaled_right br lower)
  rw [ab]
  exact scaled_small bs c.power

/-- The orbit cannot have four half-turn mismatches. -/
theorem Circuit.no_pairs (w : Cuts T n i a b) : False := by
  obtain ⟨k₁,v₁⟩ := prefix_exists Y i a
  obtain ⟨k₂,v₂⟩ := prefix_exists Y (i+a) b
  obtain ⟨k₃,v₃⟩ := prefix_exists Y (i+n) a
  obtain ⟨k₄,v₄⟩ := prefix_exists Y (i+n+a) b
  have u := w.rotate c
  have t := u.rotate c
  rw [show i+a+b = i+n by have := w.length; omega] at t
  rcases w.huge c v₁ v₂ v₃ v₄ with h|h|h|h
  · exact w.no_long c v₁ h
  · exact u.no_long c v₂ h
  · exact t.no_long c v₃ h
  exact (t.rotate c).no_long c v₄ h

end ConjectureLab.Collatz.Returns.Half
