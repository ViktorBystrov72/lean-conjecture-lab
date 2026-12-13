module

public import ConjectureLab.Pack18.Octet

/-! # Size bounds for all local comparisons -/
@[expose] public section
namespace ConjectureLab.Pack18.Clip

variable {K e i : Nat}

theorem axes_size (hk : Level K) (he : e ≤ K) (z : Nat) :
    (nx K e z).natAbs ≤ 8388608 ∧ (ny K e z).natAbs ≤ 8388608 := by
  have a : A K e ≤ 8388608 :=
    (Nat.sub_le _ _).trans ((Nat.mul_le_mul hk.2 hk.2).trans (by decide))
  have b : B K e ≤ 8388608 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (he.trans hk.2)) hk.2).trans (by decide)
  match z with
  | 0 | 1 | 2 | _+3 => simp only [nx,ny,Int.natAbs_neg,Int.natAbs_natCast]; omega

theorem marks_size : ∀ m : Mark, Rack.mx m ≤ 4822876000 ∧ Rack.my m ≤ 4822876000 := by
  decide +kernel

theorem at_size (hk : Level K) (he : e ≤ K) (z : Nat) (m : Mark) :
    (atMark K e z m).k.natAbs ≤ 144115188075855872 := by
  obtain ⟨x,y⟩ := axes_size hk he z
  obtain ⟨u,v⟩ := marks_size m
  apply (Int.natAbs_add_le _ _).trans
  simp only [Int.natAbs_mul,Int.natAbs_natCast]
  exact (Nat.add_le_add (Nat.mul_le_mul x u) (Nat.mul_le_mul y v)).trans (by decide)

theorem inner_size (hk : Level K) (he : e ≤ K) :
    inner K e ≤ 72057594037927936 := by
  have u := he.trans hk.2
  have h : Q K e ≤ 8388608 :=
    (Nat.add_le_add (Nat.mul_le_mul hk.2 hk.2) (Nat.mul_le_mul u u)).trans (by decide)
  have pos := hk.1
  apply le_trans _ (show D*Q K e ≤ 72057594037927936 from
    (Nat.mul_le_mul_left D h).trans (by decide))
  unfold inner
  have h2 : 2*K*K-1 ≤ 4*K*K :=
    (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  exact (Nat.div_le_div_right (Nat.mul_le_mul_left (D*Q K e) h2)).trans
    (by rw [Nat.mul_div_cancel _ (by positivity)])

theorem near_valid (hk : Level K) (hi : i < K) (m j : Mark) (z : Nat) :
    Raw.allValid (near K i m j z) := by
  apply List.all_eq_true.mpr
  intro l hl
  have := List.mem_range.mp hl
  have he : i+l/4 ≤ K := by omega
  obtain ⟨u,v⟩ := axes_size hk he (l%4)
  obtain ⟨x,y⟩ := axes_size hk he z
  have a := at_size hk he (l%4) j
  have b := at_size hk he z m
  simp only [Raw.valid,near,Raw.sub,Bool.and_eq_true]
  simp only [atMark] at a b ⊢
  norm_num [offset,bias]
  omega

theorem other_valid (hk : Level K) (hi : i < K) (j : Mark) :
    Raw.allValid (other K i j) := by
  apply List.all_eq_true.mpr
  intro l hl
  have := List.mem_range.mp hl
  have he : i+l/4 ≤ K := by omega
  obtain ⟨u,v⟩ := axes_size hk he (l%4)
  have a := at_size hk he (l%4) j
  have r := inner_size hk he
  simp only [Raw.valid,other,Raw.raise,Bool.and_eq_true]
  simp only [atMark] at a ⊢
  norm_num [offset,bias]
  omega

end ConjectureLab.Pack18.Clip
