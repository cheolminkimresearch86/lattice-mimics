module

public import Work2.W8PositiveWindow
public import Work2.PairReference

@[expose] public section
open MeasureTheory Set
open scoped FourierTransform ComplexConjugate
noncomputable section
namespace Work2.W8

private def box := Ico (-(1/2):ℝ) (1/2)

private theorem box_mean (x : ℝ) :
    (∫ ξ in box, modulation x ξ) = (sineKernel x:ℂ) := by
  rw [box,Measure.restrict_congr_set Ico_ae_eq_Ioc]
  convert Work2.box_modulation x using 1
  apply integral_congr_ae
  filter_upwards with ξ
  unfold modulation
  congr 2
  push_cast
  ring

/-- The inverse Fourier transform of the unit-width triangular function is the
normalized squared sinc. The interval autocorrelation proof includes its origin. -/
theorem sine_square_inverse_triangle (x : ℝ) :
    (∫ ξ, (overlap 1 ξ:ℂ)*modulation ξ x) = (sineKernel x:ℂ)^2 := by
  let J := Icc (-1:ℝ) 1
  let f : ℝ → ℂ := J.indicator (fun ξ => modulation ξ x)
  have hc : Continuous (fun ξ => modulation ξ x) := by unfold modulation; fun_prop
  have hi : Integrable f := (integrable_indicator_iff measurableSet_Icc).mpr (hc.continuousOn.integrableOn_compact isCompact_Icc)
  have hh := interval_difference_integral (-(1/2):ℝ) 1 (hc.measurable.indicator measurableSet_Icc) hi
  rw [show (-(1/2):ℝ)+1 = 1/2 by norm_num] at hh
  have hz (ξ : ℝ) : (overlap 1 ξ:ℂ)*f ξ = (overlap 1 ξ:ℂ)*modulation ξ x := by
    by_cases h : ξ∈J
    · simp [f,h]
    · have h' : 1 ≤ |ξ| := by
        simp only [J,mem_Icc,not_and_or,not_le] at h
        rcases h with h|h
        · rw [abs_of_neg (by linarith)];linarith
        · exact le_trans h.le (le_abs_self _)
      simp [overlap,max_eq_right (sub_nonpos.mpr h')]
  change (∫ p in box, ∫ q in box, f (q-p)) = ∫ ξ, (overlap 1 ξ:ℂ)*f ξ at hh
  simp_rw [hz] at hh
  rw [←hh]
  have hrow (p : ℝ) (hp : p∈box) : (∫ q in box, f (q-p)) =
      conj (modulation x p)*(sineKernel x:ℂ) := by
    rw [←box_mean x,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=box) measurableSet_Ico] with q hq
    have h : q-p∈J := by
      obtain ⟨hp1,hp2⟩ := hp; obtain ⟨hq1,hq2⟩ := hq
      change -(1/2:ℝ) ≤ p at hp1
      change p<1/2 at hp2
      change -(1/2:ℝ) ≤ q at hq1
      change q<1/2 at hq2
      constructor <;> linarith
    rw [modulation_product,show f (q-p)=modulation (q-p) x by simp [f,h]]
    unfold modulation
    congr 2
    push_cast
    ring
  rw [integral_congr_ae ((ae_restrict_mem (μ:=volume) (s:=box) measurableSet_Ico).mono hrow),
    integral_mul_const,integral_conj,box_mean]
  simp [sq]

theorem integrable_overlap_one : Integrable (overlap 1) := by
  have h : Continuous (overlap 1) := by unfold overlap;fun_prop
  apply h.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K:=Icc (-1:ℝ) 1) isCompact_Icc
  intro x hx
  have h' : 1≤|x| := by
    simp only [mem_Icc,not_and_or,not_le] at hx
    rcases hx with hx|hx
    · rw [abs_of_neg (by linarith)];linarith
    · exact hx.le.trans (le_abs_self _)
  simp [overlap,max_eq_right (sub_nonpos.mpr h')]

theorem inverseWeight_forward {b : ℝ → ℝ} (hc : Continuous b) (hb : Integrable b)
    (hi : Integrable (inverseWeight b)) (ξ : ℝ) :
    (∫ x, inverseWeight b x * modulation ξ (-x)) = (b ξ:ℂ) := by
  have hf : Integrable (𝓕 (fun x => (b x:ℂ))) := by
    have hneg := hi.comp_neg
    simpa only [inverseWeight_eq_fourierInv,Real.fourierInv_eq_fourier_neg,
      neg_neg,Function.comp_def] using hneg
  have h := (Complex.continuous_ofReal.comp hc).fourier_fourierInv_eq hb.ofReal hf
  change 𝓕 (𝓕⁻ (fun x => (b x:ℂ))) = (fun x => (b x:ℂ)) at h
  have hξ : 𝓕 (inverseWeight b) ξ = (b ξ:ℂ) := by rw [inverseWeight_eq_fourierInv,h]
  rw [← hξ,Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul,mul_comm]
  congr 1
  unfold modulation
  congr 2
  push_cast
  ring

theorem sine_square_pairing {b : ℝ → ℝ} (hc : Continuous b) (hb : Integrable b)
    (hi : Integrable (inverseWeight b)) :
    (∫ x, inverseWeight b x*(sineKernel x:ℂ)^2) =
      ∫ ξ, ((overlap 1 ξ*b ξ:ℝ):ℂ) := by
  have hcI := continuous_inverseWeight hb
  let G (x ξ : ℝ) := (overlap 1 ξ : ℂ)*(inverseWeight b x * modulation ξ (-x))
  have hg : Integrable (Function.uncurry G) (volume.prod volume) := by
    apply (hi.norm.mul_prod integrable_overlap_one.norm).mono'
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry G overlap modulation
      fun_prop
    · apply ae_of_all;intro z; simp [Function.uncurry,G,mul_comm]
  calc
    _ = ∫ x, ∫ ξ, G x ξ := by
      apply integral_congr_ae
      filter_upwards with x
      have hx (ξ : ℝ) : G x ξ = inverseWeight b x*((overlap 1 ξ:ℂ)*modulation ξ (-x)) := by dsimp [G];ring
      simp_rw [hx,integral_const_mul,sine_square_inverse_triangle,sineKernel_neg]
    _ = ∫ ξ, ∫ x, G x ξ := integral_integral_swap hg
    _ = _ := by
      simp_rw [G,integral_const_mul,inverseWeight_forward hc hb hi,Complex.ofReal_mul]

theorem sinePairing_formula {b : ℝ → ℝ} (hc : Continuous b) (hb : Integrable b)
    (hi : Integrable (inverseWeight b)) :
    sinePairing b = b 0 + ∫ ξ, b ξ*min |ξ| 1 := by
  have h0 := inverseWeight_forward hc hb hi 0
  simp [modulation] at h0
  have hcI := continuous_inverseWeight hb
  have hsi : Integrable (fun x => inverseWeight b x*(sineKernel x:ℂ)^2) :=
    hi.norm.mono' (by apply Continuous.aestronglyMeasurable;fun_prop) (by
      apply ae_of_all; intro x
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_sineKernel_le_one _) ))
  have hbi : Integrable (fun ξ => overlap 1 ξ*b ξ) := by
    apply hb.norm.mono' (by apply Continuous.aestronglyMeasurable;unfold overlap;fun_prop)
    refine ae_of_all _ (fun x => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (le_max_right _ _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (max_le (by linarith [abs_nonneg x]) zero_le_one)
  have hmin (ξ : ℝ) : b ξ*min |ξ| 1 = b ξ-overlap 1 ξ*b ξ := by
    by_cases h : |ξ|≤1
    · rw [min_eq_left h,overlap,max_eq_left (by linarith)];ring
    · rw [min_eq_right (le_of_not_ge h),overlap,max_eq_right (by linarith)];ring
  unfold sinePairing
  simp_rw [mul_sub,mul_one,integral_sub hi hsi,inverseWeight_zero,h0,sine_square_pairing hc hb hi,
    integral_complex_ofReal,hmin,integral_sub hb hbi]
  simp
  ring

#print axioms sine_square_inverse_triangle
#print axioms sine_square_pairing
#print axioms sinePairing_formula
end Work2.W8
