module

public import ConjectureLab.CollatzHalfWeight

/-!
# Orienting the two pairs of blocks

If a prefix covering all low inputs has length greater than 120,
the input on its side is strictly lower than the opposite input.
Two opposite long prefixes are impossible. A whole lap has enough
weight to rule out long prefixes in both pairs as well.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Returns.Half

variable {Y T : ℕ → ℕ} {n F i j a b k l d : ℕ}

theorem base_swap (T : ℕ → ℕ) (i j a : ℕ) : base T j i a = base T i j a := min_comm _ _

theorem base_min (r : Run Y T) (i j a : ℕ) : a ≤ base T i j a :=
  le_min (clock_min r i a) (clock_min r j a)

theorem Prefix.long (v : Prefix Y i a k) (r : Run Y T) (w : Block T i j a)
    (h : 120 < k) : Nat.log 2 (Y i) < base T i j a := by
  have := v.expense r w (by omega)
  have := v.le
  omega

theorem Prefix.opposite_short (v : Prefix Y i a k) (u : Prefix Y j a l)
    (r : Run Y T) (w : Block T i j a) : k ≤ 120 ∨ l ≤ 120 := by
  by_contra! h
  have x := v.long r w h.1
  have y := u.long r w.symm h.2
  rw [base_swap T i j] at y
  have := w.height r
  omega

/-- If at least one prefix is long, its opposite contributes at most 120.
The lower bound d on the two half clocks can be used in either orientation. -/
private theorem prefix_cost (r : Run Y T) (w : Block T i j a)
    (v : Prefix Y i a k) (u : Prefix Y j a l)
    (p : d + Nat.log 2 (Y j) ≤ F + Nat.log 2 (Y i) + 1)
    (h : 120 < k) :
    12*a+7*(k+l) ≤ 12*base T i j a + 2500 ∧
    12*a+7*(k+l)+12*d ≤ 12*F + 2500 := by
  have x := v.long r w h
  have y : base T i j a ≤ Nat.log 2 (Y j) := by have := w.height r; omega
  have small := v.opposite_short u r w
  have := v.expense r w (by omega)
  omega

/-- A pair of consecutive blocks and their two opposites. -/
structure Cuts (T : ℕ → ℕ) (n i a b : ℕ) : Prop where
  length : a+b = n
  first : Block T i (i+n) a
  next : Block T (i+a) (i+n+a) b

variable (c : Circuit Y T n F)
include c

theorem Circuit.clock_swap (i a : ℕ) :
    base T (i+n) (i+n+n) a = base T i (i+n) a := by
  rw [base,c.clock_period,min_comm]
  rfl

theorem Circuit.block_swap (v : Block T i (i+n) a) : Block T (i+n) (i+n+n) a := by
  refine ⟨v.pos,fun t h => ?_,?_⟩
  · rw [c.clock_period,v.same t h]
  rw [c.clock_period]
  exact v.diff.symm

theorem Cuts.rotate (w : Cuts T n i a b) : Cuts T n (i+a) b a := by
  have ab := w.length
  refine ⟨by omega,?_,?_⟩
  · rw [show i+a+n = i+n+a by omega]
    exact w.next
  rw [show i+a+b = i+n by omega,show i+a+n+b = i+n+n by omega]
  exact c.block_swap w.first

theorem Circuit.paired_cost (w : Block T i (i+n) a)
    (v : Prefix Y i a k) (u : Prefix Y (i+n) a l)
    (p : d ≤ clock T i n) (q : d ≤ clock T (i+n) n)
    (h : 120 < k ∨ 120 < l) :
    12*a+7*(k+l) ≤ 12*base T i (i+n) a + 2500 ∧
    12*a+7*(k+l)+12*d ≤ 12*F + 2500 := by
  rcases h with h|h
  · exact prefix_cost c.toRun w v u ((Nat.add_le_add_right p _).trans (c.half_bits i)) h
  have s := c.half_bits (i+n)
  rw [c.values] at s
  have t := prefix_cost c.toRun w.symm u v ((Nat.add_le_add_right q _).trans s) h
  rw [base_swap T i (i+n),Nat.add_comm l k] at t
  exact t

/-- The orbit cannot have just two half-turn mismatches. -/
theorem Circuit.no_single (i : ℕ) (w : Block T i (i+n) n) : False := by
  obtain ⟨k,v⟩ := prefix_exists Y i n
  obtain ⟨l,u⟩ := prefix_exists Y (i+n) n
  have empty (i : ℕ) : Prefix Y i 0 0 := ⟨le_rfl,by simp,by simp⟩
  have h := c.cover (Nat.add_zero n) v (empty _) u (empty _)
  have t := c.paired_cost w v u (clock_min c.toRun i n) (clock_min c.toRun (i+n) n)
    (by omega)
  have := c.length
  have := c.half
  omega

theorem Cuts.cost (w : Cuts T n i a b)
    (v : Prefix Y i a k) (u : Prefix Y (i+n) a l)
    (h : 120 < k ∨ 120 < l) :
    12*a+7*(k+l) ≤ 12*base T i (i+n) a + 2500 ∧
    12*a+7*(k+l)+12*(base T i (i+n) a + base T (i+a) (i+n+a) b) ≤ 12*F + 2500 := by
  apply c.paired_cost w.first v u _ _ h
  · rw [← w.length,clock_add c.toRun,w.length]
    exact Nat.add_le_add (min_le_left _ _) (min_le_left _ _)
  rw [← w.length,clock_add c.toRun,w.length]
  exact Nat.add_le_add (min_le_right _ _) (min_le_right _ _)

/-- One of the four prefixes is very long. The proof allows a short
opposite prefix in each pair. -/
theorem Cuts.huge {k₁ k₂ k₃ k₄ : ℕ} (w : Cuts T n i a b)
    (v₁ : Prefix Y i a k₁) (v₂ : Prefix Y (i+a) b k₂)
    (v₃ : Prefix Y (i+n) a k₃) (v₄ : Prefix Y (i+n+a) b k₄) :
    8600000000 ≤ k₁ ∨ 8600000000 ≤ k₂ ∨ 8600000000 ≤ k₃ ∨ 8600000000 ≤ k₄ := by
  have all := c.cover w.length v₁ v₂ v₃ v₄
  by_contra! small
  have one := v₁.opposite_short v₃ c.toRun w.first
  have two := v₂.opposite_short v₄ c.toRun w.next
  have first := w.cost c v₁ v₃ (by omega)
  have s : Prefix Y (i+a+n) b k₄ := by rw [show i+a+n = i+n+a by omega]; exact v₄
  have next := (w.rotate c).cost c v₂ s (by omega)
  have ab := w.length
  rw [show i+a+n+b = i+n+n by omega,show i+a+b = i+n by omega,c.clock_swap,
    show i+a+n = i+n+a by omega] at next
  have := c.length
  have := c.half
  omega

end ConjectureLab.Collatz.Returns.Half
