module

public import Work2.W8Cutoffs
public import Work2.PairReference
public import Work2.Cardinal
public import Work2.SmoothSchwartz
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

/-! Explicit inverse Fourier products, cardinal values, and Schwartz realizations of the
common interval convolutions. -/
open MeasureTheory Set Filter
open scoped Convolution ContDiff FourierTransform Topology
namespace Work2.Cutoffs

noncomputable def inverse (g : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∫ ξ, modulation ξ x * (g ξ : ℂ)

theorem inverse_eq_fourierInv (g : ℝ → ℝ) (x : ℝ) :
    inverse g x = 𝓕⁻ (fun ξ => (g ξ : ℂ)) x := by
  rw [inverse,Real.fourierInv_eq']
  apply integral_congr_ae
  apply ae_of_all
  intro ξ
  simp only [modulation,RCLike.inner_apply,conj_trivial,smul_eq_mul]
  congr 2
  push_cast; ring

private theorem mod_integrable {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun t => modulation t x * (f t : ℂ)) := by
  apply hf.norm.mono'
  · apply AEStronglyMeasurable.mul
    · apply Continuous.aestronglyMeasurable
      unfold modulation; fun_prop
    · exact Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  · exact ae_of_all _ fun t => by simp

private theorem modulation_sub_mul (a b x : ℝ) :
    modulation a x * modulation (b-a) x = modulation b x := by
  rw [modulation,modulation,modulation,← Complex.exp_add]
  congr 1
  push_cast; ring

theorem inverse_convolution {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    inverse (f ⋆ g) x = inverse f x * inverse g x := by
  let M (f : ℝ → ℝ) (t : ℝ) := modulation t x * (f t : ℂ)
  have h (t : ℝ) : M (f ⋆ g) t =
      (M f ⋆[ContinuousLinearMap.mul ℂ ℂ] M g) t := by
    change modulation t x * ((∫ y, f y * g (t-y) : ℝ) : ℂ) =
      ∫ y, M f y * M g (t-y)
    rw [← integral_complex_ofReal, ← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    dsimp only [M]
    push_cast
    rw [← modulation_sub_mul y t x]
    ring
  change (∫ t, M (f ⋆ g) t) = _
  simp_rw [h]
  exact integral_convolution _ (mod_integrable hf x) (mod_integrable hg x)

theorem inverse_zero (g : ℝ → ℝ) : inverse g 0 = ((∫ t, g t):ℂ) := by
  simp [inverse,modulation,integral_complex_ofReal]

theorem inverse_halfbox (x : ℝ) : inverse (box (1/2)) x = (sineKernel x : ℂ) := by
  let B := Icc (-(1/2):ℝ) (1/2)
  have hi (t : ℝ) : modulation t x * (box (1/2) t:ℂ) = B.indicator (fun t => modulation t x) t := by
    change modulation t x * ((B.indicator (1 : ℝ → ℝ) t : ℝ) : ℂ) = _
    by_cases h : t ∈ B
    · simp only [indicator_of_mem h,Pi.one_apply,Complex.ofReal_one,mul_one]
    · simp only [indicator_of_notMem h,Complex.ofReal_zero,mul_zero]
  simp only [inverse,hi]
  rw [integral_indicator (show MeasurableSet B from measurableSet_Icc)]
  change (∫ t in Icc (-(1/2):ℝ) (1/2), modulation t x) = _
  rw [integral_Icc_eq_integral_Ioc]
  exact box_modulation x

variable {γ : ℝ} (K : Kernel γ)
theorem inverse_window (r x : ℝ) :
    inverse (window K r) x = inverse (box r) x * inverse K.density x :=
  inverse_convolution (box_integrable r) K.integrable x

theorem inverse_edge (x : ℝ) : inverse (edge K) x = sineKernel x * inverse K.density x := by
  rw [edge,inverse_window,inverse_halfbox]

theorem edge_cardinal (k : ℤ) : inverse (edge K) (k:ℝ) = if k=0 then 1 else 0 := by
  rw [inverse_edge,sineKernel_int]
  by_cases hk : k = 0
  · subst k; norm_num [inverse_zero,integral_complex_ofReal,K.mass]
  · simp [hk]

theorem window_compact (r : ℝ) : HasCompactSupport (window K r) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (window_support K r)

theorem window_smooth (hs : ContDiff ℝ ∞ K.density) (r : ℝ) : ContDiff ℝ ∞ (window K r) := by
  have hc : HasCompactSupport K.density := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal K.support isClosed_Icc)
  exact hc.contDiff_convolution_right _ (box_integrable _).locallyIntegrable hs

noncomputable def bump (γ : ℝ) (hγ : 0 < γ) : ContDiffBump (0:ℝ) where
  rIn := γ/2
  rOut := γ
  rIn_pos := by linarith
  rIn_lt_rOut := by linarith

noncomputable def smoothKernel (γ : ℝ) (hγ : 0 < γ) : Kernel γ where
  density := (bump γ hγ).normed volume
  integrable := (bump γ hγ).integrable_normed
  nonneg := (bump γ hγ).nonneg_normed
  even := (bump γ hγ).normed_neg
  mass := (bump γ hγ).integral_normed
  support := by
    rw [ContDiffBump.support_normed_eq,Real.ball_eq_Ioo]
    simpa [bump] using (Ioo_subset_Icc_self : Ioo (-γ) γ ⊆ Icc (-γ) γ)

theorem smoothKernel_smooth (hγ : 0 < γ) : ContDiff ℝ ∞ (smoothKernel γ hγ).density :=
  (bump γ hγ).contDiff_normed

noncomputable def freqTest (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density) (r : ℝ) : SchwartzMap ℝ ℂ :=
  Work2.schwartzOfCompactSmooth (fun x => (window K r x:ℂ))
    (Complex.ofRealCLM.contDiff.comp (window_smooth K hs r))
    ((window_compact K r).comp_left Complex.ofReal_zero)

noncomputable def physicalTest (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density) (r : ℝ) : SchwartzMap ℝ ℂ :=
  (FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).symm (freqTest K hs r)

theorem physicalTest_apply (hs : ContDiff ℝ ∞ K.density) (r x : ℝ) :
    physicalTest K hs r x = inverse (window K r) x := by
  rw [inverse_eq_fourierInv]
  simp only [physicalTest,FourierTransform.fourierCLE_symm_apply,SchwartzMap.fourierInv_coe]
  rfl

theorem physicalTest_fourier (hs : ContDiff ℝ ∞ K.density) (r x : ℝ) :
    𝓕 (physicalTest K hs r) x = (window K r x : ℂ) :=
  DFunLike.congr_fun ((FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).apply_symm_apply (freqTest K hs r)) x

theorem physicalTest_band (hs : ContDiff ℝ ∞ K.density) (r : ℝ) :
    tsupport (𝓕 ((physicalTest K hs r) : ℝ → ℂ)) ⊆ Icc (-r-γ) (r+γ) := by
  apply (closure_mono _).trans (window_support K r)
  intro x hx
  exact fun h => hx (by rw [←SchwartzMap.fourier_coe,physicalTest_fourier,h,Complex.ofReal_zero])

theorem physicalTest_real (hs : ContDiff ℝ ∞ K.density) (r x : ℝ) :
    star (physicalTest K hs r x) = physicalTest K hs r x := by
  simp only [physicalTest_apply,inverse]
  change (starRingEnd ℂ) _ = _
  rw [← integral_conj,← integral_neg_eq_self (fun t => modulation t x*(window K r t:ℂ))]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp [modulation,← Complex.exp_conj,window_even,Complex.conj_ofNat]

#print axioms inverse_window
#print axioms edge_cardinal
#print axioms physicalTest_fourier
#print axioms physicalTest_band
#print axioms physicalTest_real
end Work2.Cutoffs
