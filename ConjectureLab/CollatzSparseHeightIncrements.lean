module

public import ConjectureLab.CollatzSparseSeparation
public import ConjectureLab.CollatzSparseHeightTranslations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# From exceptional height increases to an effective bound

The analytic premise bounds a finite set of dyadic indices of segments
whose height increases sufficiently fast. A large group must take time
greater than 1/2048 of the time already spent. We count its cost using
elapsed time even when the height decreases between two such groups.
-/

@[expose] public section
namespace ConjectureLab.Collatz.Sparse.HeightIncrements

open Finset Real

noncomputable section

variable {E : Finset ℕ} {l k x t m s B D A g p r : ℕ}

/-- The height in bits of the right endpoint of the unit interval. -/
def h (x : ℕ) : ℝ := log ((x : ℝ) + 1) / log 2

def V (B s x : ℕ) : ℝ := h x + B + (s : ℝ) / 2048

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

theorem h_nonneg (x : ℕ) : 0 ≤ h x := by
  apply div_nonneg _ log_two_pos.le
  exact log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) x])

theorem V_nonneg (B s x : ℕ) : 0 ≤ V B s x := by
  unfold V
  have := h_nonneg x
  positivity

theorem h_step (x : ℕ) : h (shortcut x) ≤ h x + 2/3 := by
  have a : (2:ℝ)*((shortcut x:ℝ)+1) ≤ 3*((x:ℝ)+1) := by
    exact_mod_cast (show 2*(shortcut x+1) ≤ 3*(x+1) by
      unfold shortcut
      split <;> omega)
  have b := log_le_log (by positivity) a
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)] at b
  have c := log_le_log (by positivity) (show (3:ℝ)^3 ≤ 2^5 by norm_num)
  rw [log_pow,log_pow] at c
  norm_num at c
  unfold h
  apply (mul_le_mul_iff_left₀ log_two_pos).mp
  rw [add_mul,div_mul_cancel₀ _ log_two_pos.ne',div_mul_cancel₀ _ log_two_pos.ne']
  linarith only [b,c]

theorem h_segment (x t : ℕ) :
    h (orbit shortcut t x) ≤ h x + (2/3)*(t:ℝ) := by
  induction t with
  | zero => simp [orbit]
  | succ t ih =>
    rw [shortcut_orbit_add,Nat.cast_succ]
    change h (shortcut (orbit shortcut t x)) ≤ _
    exact (h_step _).trans (by linarith only [ih])

theorem V_segment (B s x t : ℕ) :
    V B (s+t) (orbit shortcut t x) ≤ V B s x + (3/4)*(t:ℝ) := by
  unfold V
  rw [Nat.cast_add]
  linarith only [h_segment x t,Nat.cast_nonneg (α:=ℝ) t]

theorem length_cost (cap : 2^t ≤ 3^l*(x+1)) :
    (t:ℝ) ≤ h x + 2*l := by
  have hi : (2:ℝ)^t ≤ 3^l*((x:ℝ)+1) := by exact_mod_cast cap
  have p := log_le_log (by positivity) hi
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at p
  have c := log_le_log (by positivity) (show (3:ℝ) ≤ 2^2 by norm_num)
  rw [log_pow] at c
  norm_num at c
  unfold h
  apply (mul_le_mul_iff_left₀ log_two_pos).mp
  rw [add_mul,div_mul_cancel₀ _ log_two_pos.ne']
  linarith only [p,mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) l)]

theorem V_block (base : 2*l ≤ B) (s : ℕ) (e : Translated l x t) :
    V B (s+t) (orbit shortcut t x) ≤ 2 * V B s x := by
  have u : (t:ℝ) ≤ V B s x := by
    have a : (2:ℝ)*l ≤ B := by exact_mod_cast base
    unfold V
    linarith only [length_cost e.size,a,Nat.cast_nonneg (α:=ℝ) s]
  linarith only [V_segment B s x t,u,Nat.cast_nonneg (α:=ℝ) t]

theorem V_blocks (base : 2*l ≤ B) (s : ℕ) (e : Description l k x t) :
    V B (s+t) (orbit shortcut t x) ≤ (2:ℝ)^k * V B s x := by
  induction e with
  | nil => simp [orbit]
  | @step k x t r prev next ih =>
    have b := V_block base (s+t) next
    rw [shortcut_orbit_add,← add_assoc,pow_succ']
    exact b.trans (by linarith only [ih])

/-- The second slot counts how many whole intervals of length 2^j
have elapsed, truncated to 4096. -/
def passed (E : Finset ℕ) (s : ℕ) : Finset (ℕ × ℕ) :=
  (E ×ˢ range 4096).filter fun ij => (ij.2+1)*2^ij.1 ≤ s

theorem passed_mono (E : Finset ℕ) (le : s ≤ t) : passed E s ⊆ passed E t := by
  intro i hi
  obtain ⟨mem,a⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem,a.trans le⟩

theorem count_le (E : Finset ℕ) (s : ℕ) : (passed E s).card ≤ 4096 * E.card := by
  unfold passed
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product,card_range,mul_comm]

theorem count_lt (mem : Nat.log 2 t ∈ E) (big : s < 2048*t) :
    (passed E s).card < (passed E (s+t)).card := by
  let a := 2^Nat.log 2 t
  have pa : 0 < a := Nat.two_pow_pos _
  have lo : a ≤ t := Nat.pow_log_le_self 2 (by omega)
  have hi : t < a*2 := by
    simpa only [a,pow_succ] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) t
  let i := s / a
  have i_lt : i < 4096 := (Nat.div_lt_iff_lt_mul pa).mpr (by omega)
  have pre : s < (i+1)*a := (Nat.div_lt_iff_lt_mul pa).mp (Nat.lt_succ_self i)
  have post : (i+1)*a ≤ s+t := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self s a) lo
  refine card_lt_card ⟨passed_mono E (Nat.le_add_right _ _),?_⟩
  intro rev
  have witness : (Nat.log 2 t,i) ∈ passed E (s+t) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem,mem_range.mpr i_lt⟩,post⟩
  exact pre.not_ge (mem_filter.mp (rev witness)).2

def weight (E : Finset ℕ) (m s : ℕ) : ℝ := 2^(m * (passed E s).card)

theorem weight_one (E : Finset ℕ) (m s : ℕ) : 1 ≤ weight E m s := by
  unfold weight
  exact one_le_pow₀ (by norm_num)

theorem weight_mono (E : Finset ℕ) (m : ℕ) (le : s ≤ t) :
    weight E m s ≤ weight E m t := by
  unfold weight
  exact pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_left _ (card_le_card (passed_mono E le)))

theorem weight_grow (mem : Nat.log 2 t ∈ E) (big : s < 2048*t) (m : ℕ) :
    (2:ℝ)^m * weight E m s ≤ weight E m (s+t) := by
  unfold weight
  rw [← pow_add,add_comm m,← Nat.mul_succ m]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (count_lt mem big))

/-- The interval theorem supplies this premise in the mathematical proof.
The bit height of the source is independent of elapsed time. -/
def Exceptional (l m A : ℕ) (E : Finset ℕ) : Prop :=
  ∀ ⦃k x t⦄, k ≤ m → 0 < x → Description l k x t →
    A ≤ t → (7/4)*h x < h (orbit shortcut t x) + (t:ℝ)/2048 → Nat.log 2 t ∈ E

theorem Exceptional.growth (f : Exceptional l m A E)
    (allow : A ≤ B) (size : k ≤ m) (px : 0 < x)
    (e : Description l k x t)
    (big : (7/4)*V B s x < V B (s+t) (orbit shortcut t x)) :
    Nat.log 2 t ∈ E ∧ s < 2048*t := by
  have lt : V B s x < (t:ℝ) := by linarith only [big,V_segment B s x t]
  unfold V at big lt
  rw [Nat.cast_add] at big
  have cap : B < t := by
    exact_mod_cast (show (B:ℝ) < t by
      linarith only [lt,h_nonneg x,Nat.cast_nonneg (α:=ℝ) s])
  have sn := Nat.cast_nonneg (α:=ℝ) s
  have bn := Nat.cast_nonneg (α:=ℝ) B
  refine ⟨f size px e (allow.trans cap.le) ?_, ?_⟩
  · linarith only [big,sn,bn]
  exact_mod_cast (show (s:ℝ) < 2048*t by linarith only [lt,bn,h_nonneg x])

theorem Exceptional.step (f : Exceptional l m A E) (base : 2*l ≤ B)
    (allow : A ≤ B) (s : ℕ) (size : k ≤ m) (px : 0 < x)
    (e : Description l k x t) :
    V B (s+t) (orbit shortcut t x) * weight E m s ≤
      (7/4) * V B s x * weight E m (s+t) := by
  have wn : 0 ≤ weight E m s := le_trans zero_le_one (weight_one _ _ _)
  have vn := V_nonneg B s x
  rcases le_or_gt (V B (s+t) (orbit shortcut t x)) ((7/4) * V B s x) with sm|big
  · exact mul_le_mul sm (weight_mono E m (Nat.le_add_right _ _)) wn (by positivity)
  obtain ⟨mem,lt⟩ := f.growth allow size px e big
  have cap := (V_blocks base s e).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) size) vn)
  calc
    _ ≤ (2:ℝ)^m * V B s x * weight E m s := mul_le_mul_of_nonneg_right cap wn
    _ = V B s x * (2^m * weight E m s) := by ring
    _ ≤ V B s x * weight E m (s+t) :=
      mul_le_mul_of_nonneg_left (weight_grow mem lt m) vn
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [vn])
      (le_trans zero_le_one (weight_one _ _ _))

theorem combine {a b c i j k u v : ℝ} (hj : 0 < j) (hi : 0 ≤ i) (hv : 0 ≤ v)
    (hk : 0 ≤ k) (first : b*i ≤ u*a*j) (last : c*j ≤ v*b*k) :
    c*i ≤ (v*u)*a*k := by
  apply le_of_mul_le_mul_right _ hj
  calc
    _ = (c*j)*i := by ring
    _ ≤ (v*b*k)*i := mul_le_mul_of_nonneg_right last hi
    _ = (v*k)*(b*i) := by ring
    _ ≤ (v*k)*(u*a*j) := mul_le_mul_of_nonneg_left first (mul_nonneg hv hk)
    _ = _ := by ring

theorem Exceptional.iterate (f : Exceptional l m A E) (base : 2*l ≤ B)
    (allow : A ≤ B) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (e : Description l k x t) (s : ℕ) :
    V B (s+t) (orbit shortcut t x) * weight E m s ≤
      (7/4)^g * V B s x * weight E m (s+t) := by
  induction g generalizing k x t s with
  | zero =>
    rw [Nat.mul_zero] at size
    obtain rfl := Nat.eq_zero_of_le_zero size
    cases e
    simp [orbit]
  | succ g ih =>
    rw [Nat.mul_succ] at size
    obtain ⟨i,hi,j,hj,rfl⟩ : ∃ i ≤ m, ∃ j ≤ m*g, k=i+j :=
      ⟨min k m,by omega,k-min k m,by omega,by omega⟩
    obtain ⟨a,b,rfl,front,tail⟩ := e.split
    have u := f.step base allow s hi px front
    have v := ih hj (shortcut_positive px a) tail (s+a)
    rw [shortcut_orbit_add,← add_assoc s a b,pow_succ]
    exact combine (lt_of_lt_of_le zero_lt_one (weight_one _ _ _))
      (le_trans zero_le_one (weight_one _ _ _)) (by positivity)
      (le_trans zero_le_one (weight_one _ _ _)) u v

theorem weight_max (le : E.card ≤ D) (m s : ℕ) :
    weight E m s ≤ (2:ℝ)^(4096*m*D) := by
  unfold weight
  apply pow_le_pow_right₀ (by norm_num)
  rw [mul_comm 4096 m,mul_assoc]
  exact Nat.mul_le_mul_left _ ((count_le _ _).trans (Nat.mul_le_mul_left _ le))

theorem unweight {Y C : ℝ} (py : 0 ≤ Y) (pc : 0 ≤ C)
    (card : E.card ≤ D) (est : Y * weight E m s ≤ C * weight E m t) :
    Y ≤ C * 2^(4096*m*D) := by
  calc
    _ ≤ Y * weight E m s := le_mul_of_one_le_right py (weight_one _ _ _)
    _ ≤ C * weight E m t := est
    _ ≤ _ := mul_le_mul_of_nonneg_left (weight_max card _ _) pc

/-- The count of exceptional scales controls the whole segment. -/
theorem Exceptional.estimate (f : Exceptional l m A E) (card : E.card ≤ D)
    (base : 2*l ≤ B) (allow : A ≤ B) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (e : Description l k x t) :
    (t:ℝ) ≤ 2048 * ((7/4)^g * (h x + B) * 2^(4096*m*D)) := by
  have first := f.iterate base allow g size px e 0
  have hi := unweight (V_nonneg _ _ _)
    (mul_nonneg (by positivity) (V_nonneg _ _ _)) card first
  unfold V at hi
  rw [zero_add,Nat.cast_zero,zero_div,add_zero] at hi
  linarith only [hi,h_nonneg (orbit shortcut t x),Nat.cast_nonneg (α:=ℝ) B]

def threshold (m l : ℕ) := 2^25*m^2*l

def factor (m g D : ℕ) : ℝ := (7/4)^g * 2^(4096*m*D)

theorem factor_one (m g D : ℕ) : 1 ≤ factor m g D := by
  unfold factor
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    (one_le_pow₀ (by norm_num))

theorem threshold_base (pm : 0 < m) (l : ℕ) : 2*l ≤ threshold m l := by
  have one : 1 ≤ m^2 := Nat.pow_pos pm
  unfold threshold
  exact Nat.mul_le_mul_right l ((show 2 ≤ 2^25 by norm_num).trans
    (Nat.le_mul_of_pos_right _ one))

theorem normalize_aux {P : ℝ} (pp : 1 ≤ P) (pm : 0 < m) (pl : 0 < l)
    (x y : ℕ) (cost : h y ≤ 2*(h x + l))
    (est : (t:ℝ) ≤ 2048 * P * (h y + threshold m l)) :
    1 + (t:ℝ)/(h x + l) ≤ 2^37 * (m:ℝ)^2 * P := by
  have hn := h_nonneg x
  have pn : 0 ≤ P := zero_le_one.trans pp
  have den : 0 < h x + l := by positivity
  have mm : (1:ℝ) ≤ m := by exact_mod_cast pm
  let a := (2:ℝ)^25 * (m:ℝ)^2
  have pa : 3 ≤ a := by
    have le := one_le_pow₀ mm (n:=2)
    unfold a
    linarith only [le]
  have an : 0 ≤ a := by linarith only [pa]
  have cap : h y + threshold m l ≤ (2+a) * (h x + l) := by
    have b : (threshold m l:ℝ) = a * l := by
      unfold a threshold
      simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [b,add_mul]
    exact add_le_add cost (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hn) an)
  have v : (t:ℝ)/(h x + l) ≤ 2048 * P * (2+a) := by
    rw [div_le_iff₀ den,mul_assoc (2048*P)]
    exact est.trans (mul_le_mul_of_nonneg_left cap (by positivity))
  have w : 1 ≤ 2048 * P * (a-2) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) pp)
      (by linarith only [pa])
  refine (add_le_add w v).trans_eq ?_
  unfold a
  ring

theorem normalize {P : ℝ} (pp : 1 ≤ P) (pm : 0 < m) (pl : 0 < l) (x : ℕ)
    (est : (t:ℝ) ≤ 2048 * P * (h x + threshold m l)) :
    1 + (t:ℝ)/(h x + l) ≤ 2^37 * (m:ℝ)^2 * P :=
  normalize_aux pp pm pl x x
    (by linarith only [h_nonneg x,Nat.cast_nonneg (α:=ℝ) l]) est

/-- Multiplicative form of the pointwise bound. Any group count with
k ≤ m*g may be used. -/
theorem Exceptional.pointwise (f : Exceptional l m (threshold m l) E)
    (card : E.card ≤ D) (pm : 0 < m) (pl : 0 < l) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (e : Description l k x t) :
    1 + (t:ℝ)/(h x + l) ≤ 2^37 * (m:ℝ)^2 * factor m g D := by
  apply normalize (factor_one m g D) pm pl x
  refine (f.estimate card (threshold_base pm l) le_rfl g size px e).trans_eq ?_
  unfold factor
  ring

/-! ## Crossing a join with one bit of slack -/

variable {y i j : ℕ}

theorem h_join (close : x ≤ 2*y) : h x ≤ h y + 1 := by
  have u : (x:ℝ)+1 ≤ 2*((y:ℝ)+1) := by
    exact_mod_cast (show x+1 ≤ 2*(y+1) by omega)
  have v := log_le_log (by positivity) u
  rw [log_mul (by positivity) (by positivity)] at v
  unfold h
  apply (mul_le_mul_iff_left₀ log_two_pos).mp
  rw [add_mul,div_mul_cancel₀ _ log_two_pos.ne',div_mul_cancel₀ _ log_two_pos.ne']
  linarith only [v]

theorem V_join (close : x ≤ 2*y) (pb : 1 ≤ B) (s : ℕ) :
    V B s x ≤ 2 * V B s y := by
  have b : (1:ℝ) ≤ B := by exact_mod_cast pb
  unfold V
  linarith only [h_join close,h_nonneg y,b,Nat.cast_nonneg (α:=ℝ) s]

theorem tail_bits (px : 0 < x) (close : 2^r*x ≤ 2*y) : (r:ℝ) ≤ 1+h y := by
  have le : 2^r ≤ 2*(y+1) := (Nat.le_mul_of_pos_right _ px).trans
    (close.trans (by omega))
  have u : (2:ℝ)^r ≤ 2*((y:ℝ)+1) := by exact_mod_cast le
  have v := log_le_log (by positivity) u
  rw [log_mul (by positivity) (by positivity),log_pow] at v
  unfold h
  apply (mul_le_mul_iff_left₀ log_two_pos).mp
  rw [add_mul,div_mul_cancel₀ _ log_two_pos.ne',one_mul]
  exact v

theorem split_groups (pm : 0 < m) (size : i+j ≤ m*g) :
    ∃ a b : ℕ, i ≤ m*a ∧ j ≤ m*b ∧ a+b=g+1 := by
  have d := Nat.div_mul_le_self i m
  have h : i/m ≤ g := Nat.le_of_mul_le_mul_right
    (show i/m*m ≤ g*m by rw [mul_comm g]; omega) pm
  refine ⟨i/m+1,g-i/m,?_,?_,by omega⟩
  · rw [mul_comm]
    exact ((Nat.div_lt_iff_lt_mul pm).mp (Nat.lt_succ_self (i/m))).le
  rw [Nat.mul_sub,mul_comm m (i/m)]
  omega

/-- Each arc has its own count of groups. The factor for exceptional
scales is charged once for the entire path. -/
theorem Exceptional.cut (f : Exceptional l m (threshold m l) E)
    (card : E.card ≤ D) (pm : 0 < m) (pl : 0 < l) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (e : Description l k x t) (le : s ≤ t)
    (close : x ≤ 2*orbit shortcut t x) :
    1 + (t:ℝ)/(h (orbit shortcut s x) + l) ≤
      2^37 * (m:ℝ)^2 * (2*factor m (g+1) D) := by
  let B := threshold m l
  have base : 2*l ≤ B := threshold_base pm l
  have pb : 1 ≤ B := by omega
  obtain ⟨u,su,ut,rem,i,j,ij,a,b⟩ := e.boundary le
  have cost : h (orbit shortcut u x) ≤ 2*(h (orbit shortcut s x) + l) := by
    have v := h_segment (orbit shortcut s x) (u-s)
    rw [← shortcut_orbit_add,Nat.add_sub_of_le su] at v
    linarith only [v,length_cost rem,h_nonneg (orbit shortcut s x),Nat.cast_nonneg (α:=ℝ) l]
  obtain ⟨w,v,iw,jv,wv⟩ := split_groups pm (ij.le.trans size)
  have mid := V_join close pb (t-u)
  have back := f.iterate base le_rfl v jv (shortcut_positive px u) b 0
  rw [zero_add,← shortcut_orbit_add,Nat.add_sub_of_le ut] at back
  have front := f.iterate base le_rfl w iw px a (t-u)
  have joined : V B (t-u) x * weight E m 0 ≤
      (2 * (7/4)^v) * V B 0 (orbit shortcut u x) * weight E m (t-u) := by
    calc
      _ ≤ 2 * V B (t-u) (orbit shortcut t x) * weight E m 0 :=
        mul_le_mul_of_nonneg_right mid (zero_le_one.trans (weight_one _ _ _))
      _ = 2 * (V B (t-u) (orbit shortcut t x) * weight E m 0) := by ring
      _ ≤ 2 * ((7/4)^v * V B 0 (orbit shortcut u x) * weight E m (t-u)) :=
        mul_le_mul_of_nonneg_left back (by norm_num)
      _ = _ := by ring
  have both := combine (lt_of_lt_of_le zero_lt_one (weight_one _ _ _))
    (zero_le_one.trans (weight_one _ _ _)) (by positivity)
    (zero_le_one.trans (weight_one _ _ _)) joined front
  have h₀ := V_nonneg B 0 (orbit shortcut u x)
  have hi := unweight (V_nonneg _ _ _) (mul_nonneg (by positivity) h₀) card both
  rw [Nat.sub_add_cancel ut] at hi
  have f1 := factor_one m (g+1) D
  apply normalize_aux (by linarith only [f1] : 1 ≤ 2 * factor m (g+1) D) pm pl _ _ cost
  have spent : (t:ℝ) ≤ 2048 * V B t (orbit shortcut u x) := by
    unfold V
    linarith only [h_nonneg (orbit shortcut u x),Nat.cast_nonneg (α:=ℝ) B]
  refine (spent.trans (mul_le_mul_of_nonneg_left hi (by norm_num))).trans_eq ?_
  unfold V factor
  rw [Nat.cast_zero,zero_div,add_zero,← wv,pow_add]
  change _ = _ * (h (orbit shortcut u x) + B)
  ring

theorem small_height (pp : 0 < p) (low : x ≤ 16*p^16) :
    h x ≤ 5 + 16*(log (p:ℝ)/log 2) := by
  have a : 1 ≤ p^16 := Nat.pow_pos pp
  have b : (x:ℝ)+1 ≤ 2^5*(p:ℝ)^16 := by
    exact_mod_cast (show x+1 ≤ 2^5*p^16 by norm_num; omega)
  have v := log_le_log (by positivity) b
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at v
  norm_num at v
  unfold h
  apply (mul_le_mul_iff_left₀ log_two_pos).mp
  rw [add_mul,div_mul_cancel₀ _ log_two_pos.ne',mul_assoc,div_mul_cancel₀ _ log_two_pos.ne']
  exact v

theorem Exceptional.closed (f : Exceptional l m (threshold m l) E)
    (card : E.card ≤ D) (pm : 0 < m) (pl : 0 < l) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Description l k x t) (le : s ≤ t)
    (low : orbit shortcut s x ≤ 16*p^16) (close : 2^r*x ≤ 2*orbit shortcut t x) :
    1 + (p:ℝ)/((l:ℝ)+5+16*(log (p:ℝ)/log 2)) ≤
      2^39 * (m:ℝ)^2 * factor m (g+1) D := by
  have cut := f.cut card pm pl g size px e le
    ((Nat.le_mul_of_pos_left x (Nat.two_pow_pos r)).trans close)
  let z := orbit shortcut s x
  have vertex : h z + l ≤ (l:ℝ)+5+16*(log (p:ℝ)/log 2) := by
    dsimp [z]
    linarith only [small_height pp low]
  have den : 0 < h z + l := add_pos_of_nonneg_of_pos (h_nonneg _) (by positivity)
  have end_h : h (orbit shortcut t x) ≤ h z + (2/3)*(t:ℝ) := by
    have u := h_segment (orbit shortcut s x) (t-s)
    rw [← shortcut_orbit_add,Nat.add_sub_of_le le] at u
    have v : ((t-s:ℕ):ℝ) ≤ t := by exact_mod_cast Nat.sub_le t s
    exact u.trans (by unfold z; linarith only [v])
  have eq : (t:ℝ)+r=p := by exact_mod_cast len
  have place : (p:ℝ) ≤ (h z + l) + 2*t := by
    have lp : (1:ℝ) ≤ l := by exact_mod_cast pl
    linarith only [tail_bits px close,end_h,eq,lp,Nat.cast_nonneg (α:=ℝ) t]
  calc
    _ ≤ 1 + (p:ℝ)/(h z + l) :=
      add_le_add_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) den vertex) _
    _ ≤ 1 + ((h z + l) + 2*t)/(h z + l) :=
      add_le_add_right (div_le_div_of_nonneg_right place den.le) _
    _ = 2 * (1 + (t:ℝ)/(h z + l)) := by
      rw [add_div,div_self den.ne',mul_div_assoc]
      ring
    _ ≤ 2 * (2^37 * (m:ℝ)^2 * (2*factor m (g+1) D)) :=
      mul_le_mul_of_nonneg_left cut (by norm_num)
    _ = _ := by ring

/-- A point on the wrong side of a dyadic multiple, or within the
relative gap, satisfies the explicit time bound for a closed path. -/
theorem Exceptional.near (f : Exceptional l m (threshold m l) E)
    (card : E.card ≤ D) (pm : 0 < m) (pl : 0 < l) (g : ℕ) (size : k ≤ m*g)
    (px : 0 < x) (pp : 0 < p) (len : t+r=p)
    (e : Description l k x t)
    (fail : ¬Separated p r x (orbit shortcut t x) (oddSteps t x)) :
    1 + (p:ℝ)/((l:ℝ)+5+16*(log (p:ℝ)/log 2)) ≤
      2^39 * (m:ℝ)^2 * factor m (g+1) D := by
  rcases lt_or_gt_of_ne (Markers.powers_ne pp (oddSteps t x)) with lo|hi
  · have near : 32*p^15*(2^r*x) ≤ 32*p^15*orbit shortcut t x + 2^r*x :=
      le_of_not_gt (fun cut => fail (Or.inl ⟨lo,cut⟩))
    obtain ⟨i,lt,small⟩ := small_of_close px pp len lo near
    have close : 2^r*x ≤ 2*orbit shortcut t x := by
      have one : 1 ≤ p^15 := Nat.pow_pos pp
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*p^15 by positivity)
      nlinarith only [near,Nat.mul_le_mul_right (2^r*x) one,
        Nat.zero_le (p^15*(2^r*x))]
    exact f.closed card pm pl g size px pp len e lt.le small.le close
  exact False.elim (fail (Or.inr ⟨hi,increasing_separated px pp len hi⟩))

end
end ConjectureLab.Collatz.Sparse.HeightIncrements
