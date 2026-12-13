module

public import ConjectureLab.ShiftedArraysRecurrence

/-! # All fourteen formulas in the FORMULA section of OEIS A250351 (revision 10)

We split the pending positions by their oldest bit. At each split the oldest
position either stays pending or uses one of the remaining places for the
current value. This evaluates the transfer without forming a dense matrix.
-/

@[expose] public section
namespace ConjectureLab.ShiftedArraysTable
open Finset Matrix
open scoped Classical

namespace Certificate

variable {k : ℕ}

open Window

private abbrev Row (k : ℕ) := State k → ℕ

private def branch (v : Row (k+1)) (b : Bool) : Row k := fun s => v (prepend b s)

private noncomputable def part (c : ℕ) (v : Row k) : Row (k+1) :=
  fun t => ∑ s, if fits c s t then v s else 0

private noncomputable def move (v : Row k) : Row k :=
  fun t => ∑ s, if allowed s t then v s else 0

private theorem part_low (c : ℕ) (v : Row (k+1)) :
    branch (part c v) false =
      part c (branch v false) + if c = 0 then 0 else part (c-1) (branch v true) := by
  funext t
  simp only [branch, part, Pi.add_apply]
  rw [sum_states]
  by_cases h : c = 0
  · simp [h, fits_cons]
  · simp [h, fits_cons, Nat.pos_of_ne_zero h, part, branch]

private theorem part_high (c : ℕ) (v : Row (k+1)) :
    branch (part c v) true = part c (branch v true) := by
  funext t
  simp only [branch, part]
  rw [sum_states]
  simp [fits_cons]

private theorem move_succ (v : Row (k+1)) :
    move v = part 2 (branch v false) + part 1 (branch v true) := by
  funext t
  unfold move
  rw [sum_states]
  simp [allowed_iff, part, branch]

/-! ## Packing a row into one natural number

The digit at the all-false state is the least significant. We prove bounds
before any split, so addition of two intermediate rows needs no bit tricks.
-/

private def span (w k : ℕ) := 2 ^ (w * 2^k)

private def pack (w : ℕ) : {k : ℕ} → Row k → ℕ
  | 0, v => v (start 0)
  | k+1, v => pack w (branch v false) + span w k * pack w (branch v true)

private def Small (w : ℕ) (v : Row k) := ∀ s, v s < 2^w

variable {w : ℕ}

private theorem Small.branch_lt {v : Row (k+1)} (h : Small w v) (b : Bool) :
    Small w (branch v b) := fun s => h (prepend b s)

private theorem pack_add (v u : Row k) : pack w (v+u) = pack w v + pack w u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hb (b) : branch (v+u) b = branch v b + branch u b := rfl
    simp only [pack, hb, ih, Nat.mul_add]
    omega

@[simp] private theorem pack_zero : pack w (0 : Row k) = 0 := by
  have h := pack_add (w := w) (0 : Row k) 0
  rw [zero_add] at h
  omega

private theorem span_pos (w k : ℕ) : 0 < span w k := Nat.pow_pos (by decide)

private theorem pack_lt {v : Row k} (h : Small w v) : pack w v < span w k := by
  induction k with
  | zero => simpa [pack, span] using h (start 0)
  | succ k ih =>
    have hs : span w (k+1) = span w k * span w k := by
      simp only [span, pow_succ, Nat.mul_two, Nat.mul_add, pow_add]
    rw [pack, hs]
    have hl := ih (h.branch_lt false)
    have hr := ih (h.branch_lt true)
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (span w k) hr)
    rw [Nat.mul_succ]
    omega

private theorem split_low {v : Row (k+1)} (h : Small w v) :
    pack w v % span w k = pack w (branch v false) := by
  rw [pack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pack_lt (h.branch_lt false))]

private theorem split_high {v : Row (k+1)} (h : Small w v) :
    pack w v / span w k = pack w (branch v true) := by
  rw [pack, Nat.add_mul_div_left _ _ (span_pos _ _),
    Nat.div_eq_of_lt (pack_lt (h.branch_lt false)), Nat.zero_add]

private theorem pack_injective {v u : Row k} (hv : Small w v) (hu : Small w u)
    (e : pack w v = pack w u) : v = u := by
  induction k with
  | zero =>
    funext s
    rw [Subsingleton.elim s (start 0)]
    exact e
  | succ k ih =>
    have h (b) : branch v b = branch u b := by
      apply ih (hv.branch_lt b) (hu.branch_lt b)
      cases b
      · rw [← split_low hv, ← split_low hu, e]
      · rw [← split_high hv, ← split_high hu, e]
    funext s
    rw [← Fin.cons_self_tail s]
    exact congrFun (h (s 0)) (Fin.tail s)

private def highest (w : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => highest w k (x / span w k)

private theorem highest_eq {v : Row k} (h : Small w v) :
    highest w k (pack w v) = v (finish k) := by
  induction k with
  | zero => rw [highest, pack, Subsingleton.elim (start 0) (finish 0)]
  | succ k ih =>
    rw [highest, split_high h, ih (h.branch_lt true)]
    exact congrArg v (Fin.cons_self_tail (finish (k+1)))

/-- Process the remaining old bits with c slots still available. -/
private def carry (w : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, c, x => if c = 0 then span w 0 * x else x + span w 0 * x
  | k+1, c, x =>
    if x = 0 then 0 else
    let h := x / span w k
    let l := carry w k c (x % span w k)
    (if c = 0 then l else l + carry w k (c-1) h) + span w (k+1) * carry w k c h

private def step (w : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => carry w k 2 (x % span w k) + carry w k 1 (x / span w k)

private theorem carry_eq (c) {v : Row k} (h : Small w v) :
    carry w k c (pack w v) = pack w (part c v) := by
  induction k generalizing c with
  | zero =>
    rw [carry, pack, pack, pack, pack]
    have hs (s : State 0) : v s = v (start 0) := congrArg v (Subsingleton.elim _ _)
    simp only [branch, part, Fintype.sum_unique, fits_zero]
    cases c <;> simp [hs]
  | succ k ih =>
    rw [carry]
    by_cases hv : pack w v = 0
    · have h0 : Small w (0 : Row (k+1)) := fun _ => Nat.pow_pos (by decide)
      have hv0 := pack_injective h h0 (hv.trans pack_zero.symm)
      have hp : part c v = 0 := by ext; simp [part, hv0]
      rw [ite_eq_left hv, hp, pack_zero]
    · rw [ite_eq_right hv, split_low h, split_high h, pack, part_low, part_high, pack_add]
      simp only [ih _ (h.branch_lt false), ih _ (h.branch_lt true)]
      by_cases hc : c = 0 <;> simp [hc]

private theorem step_eq (hk : 0 < k) {v : Row k} (h : Small w v) :
    step w k (pack w v) = pack w (move v) := by
  cases k with
  | zero => omega
  | succ k =>
    rw [step, split_low h, split_high h, carry_eq _ (h.branch_lt false),
      carry_eq _ (h.branch_lt true), move_succ, pack_add]

private theorem Small.mono {v : Row k} {a : ℕ} (h : Small a v) (ha : a ≤ w) : Small w v :=
  fun s => lt_of_lt_of_le (h s) (Nat.pow_le_pow_right (by decide) ha)

private theorem Small.move_lt {v : Row k} (h : Small w v) : Small (k+w) (move v) := by
  intro t
  calc
    move v t < ∑ _s : State k, 2^w := by
      apply sum_lt_sum_of_nonempty univ_nonempty
      intro s _
      split
      · exact h s
      · exact Nat.pow_pos (by decide)
    _ = _ := by rw [sum_const, card_univ, state_count, smul_eq_mul, pow_add]

private def basis (k a : ℕ) : Row k := fun s => if s = start k then a else 0

private theorem pack_basis (k a : ℕ) : pack w (basis k a) = a := by
  induction k with
  | zero => simp [pack, basis]
  | succ k ih =>
    have lo : branch (basis (k+1) a) false = basis k a := by
      funext s
      have h : prepend false s = start (k+1) ↔ s = start k := by
        constructor
        · intro e
          funext i
          simpa [prepend, start] using congrFun e i.succ
        · rintro rfl
          exact Fin.cons_self_tail (start (k+1))
      simp [branch, basis, h]
    have hi : branch (basis (k+1) a) true = 0 := by
      funext s
      have h : prepend true s ≠ start (k+1) := fun e => by
        simpa [prepend, start] using congrFun e 0
      simp [branch, basis, h]
    rw [pack, lo, hi, ih, pack_zero, Nat.mul_zero, Nat.add_zero]

private theorem basis_lt {a : ℕ} (ha : a < 2^w) : Small w (basis k a) := by
  intro s
  unfold basis
  split <;> omega

private def advance (w k : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | j+1, x => step w k (advance w k j x)

private noncomputable def steps (v : Row k) : ℕ → Row k
  | 0 => v
  | j+1 => move (steps v j)

private theorem steps_lt {v : Row k} (h : Small w v) (j : ℕ) :
    Small (j*k+w) (steps v j) := by
  induction j with
  | zero => simpa [steps] using h
  | succ j ih =>
    rw [steps, Nat.succ_mul, show j*k+k+w = k+(j*k+w) by omega]
    exact ih.move_lt

private theorem advance_eq (hk : 0 < k) {a : ℕ} {v : Row k} (h : Small a v)
    {j : ℕ} (hw : j*k+a ≤ w) :
    advance w k j (pack w v) = pack w (steps v j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.succ_mul] at hw
    have he : j*k+a ≤ w := by omega
    rw [advance, steps, ih he, step_eq hk ((steps_lt h j).mono he)]

private def ints (v : Row k) : State k → ℤ := fun s => v s

private theorem ints_move (v : Row k) : ints (move v) = ints v ᵥ* transfer k := by
  funext t
  simp only [ints, move, vecMul, dotProduct, Nat.cast_sum]
  refine sum_congr rfl fun s _ => ?_
  by_cases h : allowed s t <;> simp [transfer, h]

private theorem ints_steps (v : Row k) (j : ℕ) :
    ints (steps v j) = ints v ᵥ* (transfer k ^ j) := by
  induction j with
  | zero => simp [steps]
  | succ j ih => rw [steps, ints_move, ih, vecMul_vecMul, pow_succ]

private theorem basis_mul (k a : ℕ) (A : Matrix (State k) (State k) ℤ) :
    ints (basis k a) ᵥ* A = (a : ℤ) • A.row (start k) := by
  funext t
  simp [vecMul, dotProduct, ints, basis, ite_mul]

/-- A single matrix entry, with enough bits for every intermediate state. -/
private def packedEntry (k limit n : ℕ) :=
  let w := (limit+k)*k+1
  highest w k (advance w k (n+k) 1)

private theorem packedEntry_eq (hk : 0 < k) {limit n : ℕ} (hn : n ≤ limit) :
    packedEntry k limit n = count n k := by
  have h : Small 1 (basis k 1) := basis_lt (by decide)
  dsimp only [packedEntry]
  have hle := Nat.add_le_add_right (Nat.mul_le_mul_right k (Nat.add_le_add_right hn k)) 1
  have he := advance_eq hk h (j := n+k) hle
  rw [pack_basis] at he
  rw [he, highest_eq ((steps_lt h (n+k)).mono hle)]
  apply Int.ofNat_inj.mp
  change ints (steps (basis k 1) (n+k)) (finish k) = _
  rw [ints_steps, basis_mul, Nat.cast_one, one_smul, count_eq_transfer]
  rfl

/-! ## Integer vector certificates

Evaluate the two nonnegative parts of a signed polynomial separately.
The following bit budget allows 64 bits for each input coefficient and
k+1 more bits for each step of Horner's rule.
-/

private def bits (k : ℕ) (cs : List ℤ) := cs.length * (k+1) + 64

private noncomputable def vector (k : ℕ) : List ℤ → Row k
  | [] => 0
  | c::cs => basis k c.toNat + move (vector k cs)

private def horner (w k : ℕ) : List ℤ → ℕ
  | [] => 0
  | c::cs => c.toNat + step w k (horner w k cs)

private def Sized (cs : List ℤ) := ∀ c ∈ cs, c.toNat < 2^64

private theorem bit_step (k : ℕ) (c : ℤ) (cs : List ℤ) :
    bits k (c::cs) = k + bits k cs + 1 := by
  rw [bits, bits, List.length_cons, Nat.succ_mul]
  omega

private theorem vector_lt (k : ℕ) {cs : List ℤ} (h : Sized cs) :
    Small (bits k cs) (vector k cs) := by
  induction cs with
  | nil => exact fun _ => Nat.pow_pos (by decide)
  | cons c cs ih =>
    have hc : Small 64 (basis k c.toNat) := basis_lt (h c (by simp))
    have ht := (ih (fun a ha => h a (List.mem_cons_of_mem c ha))).move_lt
    have hc' : Small (k + bits k cs) (basis k c.toNat) := hc.mono (by unfold bits; omega)
    intro s
    rw [vector, Pi.add_apply, bit_step, pow_succ, Nat.mul_two]
    exact Nat.add_lt_add (hc' s) (ht s)

private theorem horner_eq (hk : 0 < k) {cs : List ℤ} (h : Sized cs)
    (hw : bits k cs ≤ w) : horner w k cs = pack w (vector k cs) := by
  induction cs with
  | nil => simp [horner, vector]
  | cons c cs ih =>
    rw [bit_step] at hw
    have ht : Sized cs := fun a ha => h a (List.mem_cons_of_mem c ha)
    have hm : bits k cs ≤ w := by omega
    rw [horner, ih ht hm, step_eq hk ((vector_lt k ht).mono hm),
      vector, pack_add, pack_basis]

private def finalVector (k : ℕ) (cs : List ℤ) :=
  let w := k*k + bits k cs
  advance w k k (horner w k cs)

private theorem final_eq (hk : 0 < k) {cs : List ℤ} (h : Sized cs) :
    finalVector k cs = pack (k*k + bits k cs) (steps (vector k cs) k) := by
  dsimp only [finalVector]
  rw [horner_eq hk h (Nat.le_add_left _ _), advance_eq hk (vector_lt k h) le_rfl]

private theorem eval_vector (k : ℕ) (cs : List ℤ) (r : ℕ) :
    ints (steps (vector k cs) r) - ints (steps (vector k (cs.map (- ·))) r) =
      ∑ i ∈ range cs.length, cs[i]?.getD 0 • (transfer k ^ (i+r)).row (start k) := by
  induction cs generalizing r with
  | nil => simp
  | cons c cs ih =>
    have add_basis (a : ℕ) (v : Row k) :
        ints (basis k a + move v) = ints (basis k a) + ints v ᵥ* transfer k := by
      rw [← ints_move]
      funext s
      simp [ints]
    simp only [List.length_cons, sum_range_succ', List.getElem?_cons_zero, Option.getD_some,
      zero_add, List.getElem?_cons_succ, List.map_cons, vector, ints_steps, add_basis,
      add_vecMul, basis_mul, vecMul_vecMul, ← pow_succ', Nat.succ_add, ← Nat.add_succ]
    rw [add_sub_add_comm, ← sub_smul, Int.toNat_sub_toNat_neg]
    specialize ih (r+1)
    rw [ints_steps, ints_steps] at ih
    rw [ih, add_comm]

private def sized (cs : List ℤ) : Bool := cs.all fun c => decide (c.toNat < 2^64)

private def checkVector (k : ℕ) (cs : List ℤ) : Bool :=
  let ds := cs.map (- ·)
  sized cs && sized ds && (finalVector k cs == finalVector k ds)

private theorem checkVector_sound (hk : 0 < k) {cs : List ℤ} (h : checkVector k cs = true) :
    ∑ i ∈ range cs.length, cs[i]?.getD 0 • (transfer k ^ (i+k)).row (start k) = 0 := by
  simp only [checkVector, Bool.and_eq_true, sized, List.all_eq_true, decide_eq_true_eq,
    beq_iff_eq] at h
  obtain ⟨⟨hp, hn⟩, e⟩ := h
  have len : bits k (cs.map (- ·)) = bits k cs := by simp [bits]
  have hs := steps_lt (vector_lt k hn) k
  rw [final_eq hk hp, final_eq hk hn, len] at e
  rw [len] at hs
  have he := pack_injective (steps_lt (vector_lt k hp) k) hs e
  rw [← eval_vector, he, sub_self]

/-- In lag order, q₀ = 1 and the recurrence coefficients are −q₁, …, −q_d. -/
def Column (k : ℕ) (q : List ℤ) : Prop :=
  ∀ n, ∑ j ∈ range q.length, q[j]?.getD 0 * (count (n+(q.length-1-j)) k : ℤ) = 0

private theorem column_of_check {q : List ℤ} (hk : 0 < k) (hq : 0 < q.length)
    (h : checkVector k q.reverse = true) : Column k q := by
  intro n
  have hv := checkVector_sound hk h
  rw [List.length_reverse, ← Nat.sub_add_cancel hq] at hv
  have e := recurrence_of_certificate (k := k) (d := q.length-1)
    (fun i => q.reverse[i]?.getD 0) hv n
  rw [Nat.sub_add_cancel hq] at e
  rw [← sum_range_reflect] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [List.getElem?_reverse (by omega), show q.length-1-(q.length-1-j) = j by omega]

/-! ## Polynomial certificates -/

open Polynomial

/-- Coefficients are in increasing order of degree. -/
def value (x : ℤ) : List ℤ → ℤ
  | [] => 0
  | c::cs => c + x * value x cs

private noncomputable def poly : List ℤ → ℤ[X]
  | [] => 0
  | c::cs => C c + X * poly cs

private theorem eval_poly (cs : List ℤ) (x : ℤ) : (poly cs).eval x = value x cs := by
  induction cs with
  | nil => simp [poly, value]
  | cons c cs ih => simp [poly, value, ih]

private theorem degree_poly (cs : List ℤ) : (poly cs).natDegree ≤ cs.length - 1 := by
  induction cs with
  | nil => simp [poly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [poly]
    | cons d ds =>
      rw [poly]
      apply le_trans (natDegree_add_le _ _)
      refine max_le ?_ (le_trans natDegree_mul_le ?_)
      · simp
      · simp only [List.length_cons, natDegree_X] at *
        omega

private def checkRow (n first : ℕ) (cs : List ℤ) : Bool :=
  (List.range (n+1)).all fun i =>
    (packedEntry (first+i) n n : ℤ) == value (first+i : ℕ) cs

/-- The row formula holds throughout the polynomial range, including width zero
where that width is in range. -/
def RowFormula (n : ℕ) (cs : List ℤ) : Prop :=
  ∀ k : ℕ, n ≤ k+2 → (count n k : ℤ) = value k cs

private theorem row_of_check {n first : ℕ} {cs : List ℤ} (hcs : cs.length = n+1)
    (hf : 0 < first) (hfirst : n ≤ first+2)
    (h : checkRow n first cs = true) : RowFormula n cs := by
  have hp : (poly cs).natDegree ≤ n := by simpa [hcs] using degree_poly cs
  have he : rowPolynomial n = poly cs := by
    apply row_of_certificate (poly cs) hp hfirst
    intro i
    have hi := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
    rw [packedEntry_eq (by omega) le_rfl, beq_iff_eq] at hi
    rw [eval_poly]
    exact hi
  intro k hk
  rw [count_eq_row _ _ hk, he, eval_poly]

/-! ## The seven rows and seven columns in A250351 -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

theorem row1 : RowFormula 1 [1, 1] :=
  row_of_check (first := 1) rfl (by decide) (by decide) (by decide +kernel)

theorem row2 : RowFormula 2 [1, 2, 1] :=
  row_of_check (first := 1) rfl (by decide) (by decide) (by decide +kernel)

theorem row3 : RowFormula 3 [2, 2, 3, 1] :=
  row_of_check (first := 1) rfl (by decide) (by decide) (by decide +kernel)

theorem row4 : RowFormula 4 [1, 9, 2, 4, 1] :=
  row_of_check (first := 2) rfl (by decide) (by decide) (by decide +kernel)

theorem row5 : RowFormula 5 [0, 5, 25, 0, 5, 1] :=
  row_of_check (first := 3) rfl (by decide) (by decide) (by decide +kernel)

theorem row6 : RowFormula 6 [98, -61, 25, 55, -5, 6, 1] :=
  row_of_check (first := 4) rfl (by decide) (by decide) (by decide +kernel)

theorem row7 : RowFormula 7 [-744, 1252, -532, 105, 105, -14, 7, 1] :=
  row_of_check (first := 5) rfl (by decide) (by decide) (by decide +kernel)

theorem column1 : Column 1 [1, -2] :=
  column_of_check (by decide) (by decide) (by decide +kernel)

theorem column2 : Column 2 [1, -3, 0, 1] :=
  column_of_check (by decide) (by decide) (by decide +kernel)

theorem column3 : Column 3 [1, -4, 0, 2, 5, 0, -1] :=
  column_of_check (by decide) (by decide) (by decide +kernel)

theorem column4 : Column 4 [1, -5, 0, 4, 9, 36, -7, -23, -13, -2, 5, 0, -1] :=
  column_of_check (by decide) (by decide) (by decide +kernel)

theorem column5 : Column 5 [1, -6, 0, 8, 12, 66, 332, -132, -447, -294, -630, -396, 484, 222,
    -192, 188, 144, -114, -50, 12, -21, -16, 0, 0, 1] :=
  column_of_check (by decide) (by decide) (by decide +kernel)

theorem column6 : Column 6 [1, -7, 0, 12, 32, 101, 623, 3703, -2630, -10358, -15805, -19448,
    -41930, -17560, 133023, 179079, 42337, -101951, 34974, 21497, -198775, -430980, -205427,
    195761, 191518, 100666, 82593, 182721, 26175, -61736, -73291, -56839, 14702, 18860, 26635,
    3079, -4310, -5890, 1330, 882, -37, 321, 191, -119, -25, 9, 1, 0, 1] :=
  column_of_check (by decide) (by decide) (by decide +kernel)

theorem column7 : Column 7 [1, -8, 0, 18, 64, 144, 1023, 7462, 50254, -51730, -230522, -462386,
    -606496, -2314556, -6492534, -3015246, 32686969, 56156648, 22222255, -37778062, 133500032,
    423997068, -37330474, -1234597870, -2096244076, -1137179130, 63638234, -1509454388,
    -7609560278, -1566140772, 17385536276, 23375927730, 7560879946, 400693934, 31315634874,
    52304209876, -13556270205, -64286008726, -40562030384, -7552957976, -4268720644,
    -38846285608, -20691716482, 35082852790, 40387707510, -18250266798, 2447243584, 39120362402,
    21117298662, 3971586208, -17179443921, -7596278750, 8284863470, 4158670904, -5207757517,
    2273930870, 2831633930, -784990010, 1075365198, 88842932, 698132977, 1420507426, -198429399,
    -1047540094, -98749007, 478937730, 51431411, -120261302, -227130666, -80514422, 111494481,
    55853740, -28129177, -54334330, -21041308, 16573778, 14560632, -2104312, -3508436, -1423450,
    710759, 1067782, 310466, -23772, -225040, -10324, 15769, -3164, 5148, -106, 573, -298, 0, 8,
    7, 0, 1] :=
  column_of_check (by decide) (by decide) (by decide +kernel)


/-! ## Minimality for the seven columns

Each list below gives the first coefficients of a combination of shifts.
Modulo 5 its first d terms are 0, …, 0, 1. We share a bit budget across
the evaluations so that the kernel can reuse the same matrix powers.
-/

private def checkOrder (k d : ℕ) (cs : List ℕ) : Bool :=
  let b := shifted (packedEntry k (d+cs.length)) cs
  ((List.range (d-1)).all fun i => b i % 5 == 0) && (b (d-1) % 5 != 0)

private theorem shifted_eq (hk : 0 < k) {limit : ℕ} (cs : List ℕ) (n : ℕ)
    (h : n+cs.length ≤ limit) :
    shifted (packedEntry k limit) cs n = shifted (fun i => count i k) cs n := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.length_cons] at h
    rw [shifted, shifted, packedEntry_eq hk (by omega), ih _ (by omega)]

private theorem order_of_check {d : ℕ} (hk : 2 ≤ k) (cs : List ℕ) (h : checkOrder k d cs = true) :
    OrderAtLeast k d := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hk' : 0 < k := by omega
  simp only [checkOrder, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne] at h
  apply order_of_witness (p := 5) hk cs
  · intro i hi
    have he := h.1 i (List.mem_range.mpr hi)
    rwa [shifted_eq hk' cs _ (by omega)] at he
  · have he := h.2
    rwa [shifted_eq hk' cs _ (by omega)] at he

theorem minimal1 : OrderAtLeast 1 1 := by
  intro x m h
  have hc : 0 < count m 1 := by
    rw [count]
    let w : Word m 1 := fun _ => 0
    have hw : valid w := by
      rintro ⟨⟨i,j,l⟩, hij, _⟩ ⟨he, _⟩
      change i < j at hij
      change entry w i = entry w j at he
      exact hij.ne (Fin.ext (by simpa [entry, w] using he))
    exact Fintype.card_pos_iff.mpr ⟨⟨w, hw⟩⟩
  have hm := h m le_rfl
  simp [hc.ne'] at hm
  funext i
  rw [Subsingleton.elim i 0]
  exact hm

theorem minimal2 : OrderAtLeast 2 3 :=
  order_of_check (by decide)
    [3, 4, 0]
    (by decide +kernel)

theorem minimal3 : OrderAtLeast 3 6 :=
  order_of_check (by decide)
    [1, 0, 0, 2, 2, 0]
    (by decide +kernel)

theorem minimal4 : OrderAtLeast 4 12 :=
  order_of_check (by decide)
    [4, 1, 2, 4, 4, 1, 3, 1, 0, 1, 1, 4]
    (by decide +kernel)

theorem minimal5 : OrderAtLeast 5 24 :=
  order_of_check (by decide)
    [0, 0, 1, 2, 3, 2, 4, 4, 4, 1, 4, 4, 3, 2, 4, 3, 3, 1, 2, 2, 1, 4, 2, 1]
    (by decide +kernel)

theorem minimal6 : OrderAtLeast 6 48 :=
  order_of_check (by decide)
    [0, 2, 3, 3, 1, 2, 3, 0, 3, 1, 0, 2, 1, 1, 4, 4, 4, 2, 1, 2, 4, 0, 1, 2, 3, 2, 4, 2,
     0, 1, 2, 2, 3, 2, 1, 0, 1, 1, 3, 4, 3, 1, 0, 2, 4, 1, 3, 0]
    (by decide +kernel)

theorem minimal7 : OrderAtLeast 7 96 :=
  order_of_check (by decide)
    [2, 0, 0, 4, 3, 3, 1, 3, 1, 0, 4, 0, 4, 2, 1, 0, 4, 2, 0, 4, 0, 1, 4, 1, 3, 2, 0, 3,
     4, 0, 1, 2, 2, 0, 3, 3, 0, 2, 1, 1, 4, 3, 1, 2, 2, 3, 3, 1, 1, 1, 4, 1, 0, 0, 3, 2,
     0, 4, 2, 0, 4, 3, 2, 3, 3, 3, 3, 1, 4, 2, 0, 1, 1, 4, 3, 0, 4, 1, 0, 2, 3, 0, 3, 2,
     1, 3, 2, 0, 2, 0, 0, 3, 2, 0, 0, 3]
    (by decide +kernel)

/-- The terms before the polynomial cutoffs in A250354 and A250355. -/
theorem initial_rows :
    count 5 1 = 32 ∧ count 5 2 = 216 ∧ count 6 1 = 64 ∧ count 6 2 = 622 ∧ count 6 3 = 3349 := by
  have h₅ (k : ℕ) (hk : 0 < k) := packedEntry_eq (limit := 6) (n := 5) hk (by decide)
  have h₆ (k : ℕ) (hk : 0 < k) := packedEntry_eq (limit := 6) (n := 6) hk (by decide)
  rw [← h₅ 1 (by decide), ← h₅ 2 (by decide),
    ← h₆ 1 (by decide), ← h₆ 2 (by decide), ← h₆ 3 (by decide)]
  decide +kernel

end Certificate

end ConjectureLab.ShiftedArraysTable
