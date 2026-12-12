module

public import ConjectureLab.Orourke.RemoteArithmetic
public import ConjectureLab.Orourke.RemoteMaxima
public import ConjectureLab.Orourke.RemoteWallPair

/-!
# Distant turns, from the exact series to contact on an extremal branch

For each normalized relaxed maximizer, all its strict positive
contractions have a sharp clearance threshold determined by the scale.
At least one contraction of one branch passes exactly at its threshold
if and only if an ordinary maximizer exists. In that case one branch
works simultaneously at every distant length and every such scale.
-/

@[expose] public section

namespace OrourkeSofa.Remote.Distant

open Set Filter Topology Discrete Arithmetic Limit Clearance Opposition

noncomputable section

def V : ℝ := 6 - ∑' k, summand k

def margins (M : ℝ) (B : Set P) : Set ℝ :=
  {r | 0 ≤ r ∧ r < 1/2 ∧ passesApart M r B}

variable {M w r : ℝ} {f : Code} {B : Set P}

lemma copy_compact (hc : IsCompact B) (w : ℝ) : IsCompact (copyAt w B) :=
  hc.image (show Continuous (fun p : P => w • p) by fun_prop)

lemma copy_connected (hb : IsConnected B) (w : ℝ) : IsConnected (copyAt w B) :=
  hb.image _ (show Continuous (fun p : P => w • p) by fun_prop).continuousOn

lemma twice_scaled (B : Set P) (w : ℝ) {u : ℝ} (hu : 0 < u) :
    copyAt u (copyAt (w/u) B) = copyAt w B := by
  rw [copyAt,copyAt,copyAt,image_image]
  simp only [smul_smul,mul_div_cancel₀ w hu.ne']

theorem profile (hM : 6 ≤ M) (hf : codeOK f) (hw : 0 < w) :
    Ico 0 ((1-w)/2) ⊆ margins M (copyAt w (readBody f)) ∧
      margins M (copyAt w (readBody f)) ⊆ Icc 0 ((1-w)/2) := by
  obtain ⟨hi,hc,hb,ht,hv⟩ := code_maximizes hf
  constructor
  · rintro r ⟨hr,hr'⟩
    have hu : 0 < 1-2*r := by linarith
    have he := mul_div_cancel₀ (M+2*r) hu.ne'
    have hL := long_enough hM hr hu rfl he
    have h₀ := div_pos hw hu
    have h₁ : w/(1-2*r) < 1 := (div_lt_one hu).mpr (by linarith)
    have h := (trace_iff_copies hi hc hb).mp ht _ h₀ h₁ _ hL
    refine ⟨hr,by linarith,(spaced_iff hM hr (copy_compact hc w)).mpr ?_⟩
    have hp := insert_margin hM hr hu rfl he (to_physical hL h)
    rwa [twice_scaled _ _ hu] at hp
  · rintro r ⟨hr,hr',h⟩
    have u := opposed_bound hM hr hr' (copy_compact hc w) (copy_connected hb w) h
    rw [copy_volume hc hw,hv] at u
    have hh := le_of_mul_le_mul_right u (positive_value hM)
    refine ⟨hr,?_⟩
    by_contra! gt
    exact not_lt.mpr hh (pow_lt_pow_left₀ (by linarith) (by linarith) (by decide))

theorem profile_lub (hM : 6 ≤ M) (hf : codeOK f) (hw : 0 < w) (hw' : w < 1) :
    IsLUB (margins M (copyAt w (readBody f))) ((1-w)/2) := by
  obtain ⟨incl,upper⟩ := profile hM hf hw
  refine ⟨fun _ h => (upper h).2,?_⟩
  intro x hx
  have hl : Ico 0 ((1-w)/2) ⊆ Iic x := fun _ h => hx (incl h)
  have he := closure_minimal hl isClosed_Iic
  rw [closure_Ico (by linarith)] at he
  exact he ⟨by linarith,le_rfl⟩

lemma critical_parameters (hw : 0 < w) (hw' : w < 1) :
    0 ≤ (1-w)/2 ∧ (1-w)/2 < 1/2 ∧ 1-2*((1-w)/2) = w :=
  ⟨by linarith,by linarith,by ring⟩

theorem one_critical_copy (hM : 6 ≤ M) (hf : codeOK f) (hw : 0 < w) (hw' : w < 1)
    (h : (1-w)/2 ∈ margins M (copyAt w (readBody f))) : V ∈ physicalVolumes M := by
  obtain ⟨_,hc,hb,_,hv⟩ := code_maximizes hf
  obtain ⟨hr,hr',he⟩ := critical_parameters hw hw'
  refine (protected_attainment hM hr hr').mp ?_
  rw [he]
  exact ⟨_,copy_compact hc w,copy_connected hb w,redistribute hM hr (copy_compact hc w) h.2.2,
    by rw [copy_volume hc hw,hv]⟩

theorem all_critical_copies (hM : 6 ≤ M) :
    V ∈ physicalVolumes M ↔
      ∃ f : Code, codeOK f ∧ ∀ N : ℝ, 6 ≤ N → ∀ w : ℝ, 0 < w → w < 1 →
        (1-w)/2 ∈ margins N (copyAt w (readBody f)) := by
  constructor
  · intro hv
    obtain ⟨f,hf,h⟩ := (attainment_iff hM).mp hv
    obtain ⟨hi,hc,hb,_,_⟩ := code_maximizes hf
    have m := (path_iff hi hc hb).mpr h
    refine ⟨f,hf,?_⟩
    intro N hN w hw hw'
    obtain ⟨hr,hr',he⟩ := critical_parameters hw hw'
    have hL := long_enough hN hr hw he.symm (mul_div_cancel₀ (N+2*((1-w)/2)) hw.ne')
    have htrav := to_physical hL (change_length hc hb (by norm_num : (6:ℝ) ≤ 7) hL m)
    refine ⟨hr,hr',(spaced_iff hN hr (copy_compact hc w)).mpr ?_⟩
    exact insert_margin hN hr hw he.symm (mul_div_cancel₀ _ hw.ne') htrav
  · rintro ⟨f,hf,h⟩
    exact one_critical_copy hM hf (by norm_num : (0:ℝ) < 1/2) (by norm_num)
      (h M hM _ (by norm_num) (by norm_num))

/-- The core physical answer in one declaration. Its witnesses work for
every distant separation, and the two endpoint questions are kept distinct. -/
theorem distant_turns (hM : 6 ≤ M) :
    IsLUB (physicalVolumes M) V ∧
    V = ∑' k, termAt k ∧
    (∀ n : ℕ, 0 < n → coefficient n / ((n:ℝ)+4)^3 ≤ V ∧
        V ≤ coefficient n / (n:ℝ)^3 ∧
        coefficient n / (n:ℝ)^3 - coefficient n / ((n:ℝ)+4)^3 ≤ 72/n) ∧
    (∃ B : ℕ → Set P, (∀ k, IsCompact (B k) ∧ IsConnected (B k) ∧
        vol (B k) = coefficient (2^k) / ((2:ℝ)^k+4)^3 ∧
        ∀ N : ℝ, 6 ≤ N → travelsStrong N (B k)) ∧
      Tendsto (fun k => vol (B k)) atTop (𝓝 V)) ∧
    openVolumes M = Ico 0 V ∧
    relaxedVolumes M = Icc 0 V ∧
    (V ∈ physicalVolumes M ↔ ∃ f : Code, codeOK f ∧
      ∃ x ∈ finish (readBody f) 1, JoinedIn (region (readBody f) 1) startFrame x) := by
  have he : sSup (physicalVolumes M) = V := (integer_series hM).2.1
  refine ⟨integer_lub hM,he.symm.trans (expansion hM).tsum_eq.symm,?_,integer_sequence,
    open_interval hM,relaxed_interval hM,attainment_iff hM⟩
  intro n hn
  rw [← he]
  exact integer_enclosure hM hn

end
end OrourkeSofa.Remote.Distant
