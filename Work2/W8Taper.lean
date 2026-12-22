module

public import Work2.W8ExplicitCutoff
public import Work2.W8Positive

@[expose] public section

/-! Positive Schwartz taper and its explicit approximation error. -/
open MeasureTheory Set Filter
open scoped Convolution ContDiff FourierTransform Topology
noncomputable section
namespace Work2.Cutoffs

variable {γ : ℝ}

def kernelFrequency (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density) : SchwartzMap ℝ ℂ :=
  Work2.schwartzOfCompactSmooth (fun t => (K.density t:ℂ)) (Complex.ofRealCLM.contDiff.comp hs)
    ((show HasCompactSupport K.density from isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal K.support isClosed_Icc)).comp_left Complex.ofReal_zero)

def kernelTest (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density) : SchwartzMap ℝ ℂ :=
  (FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).symm (kernelFrequency K hs)

theorem kernelTest_apply (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density) (x : ℝ) :
    kernelTest K hs x = inverse K.density x := by
  rw [inverse_eq_fourierInv]
  simp only [kernelTest,FourierTransform.fourierCLE_symm_apply,SchwartzMap.fourierInv_coe]; rfl

theorem kernelTest_fourier (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density) (ξ : ℝ) :
    𝓕 (kernelTest K hs) ξ = (K.density ξ:ℂ) :=
  DFunLike.congr_fun ((FourierTransform.fourierCLE ℂ (SchwartzMap _ _)).apply_symm_apply (kernelFrequency K hs)) ξ

theorem kernelTest_band (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density) :
    tsupport (𝓕 ((kernelTest K hs) : ℝ → ℂ)) ⊆ Icc (-γ) γ := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  exact K.support (fun h => hx (by rw [←SchwartzMap.fourier_coe,kernelTest_fourier,h,Complex.ofReal_zero]))

def chiTest : SchwartzMap ℝ ℂ := kernelTest (squareKernel baseKernel) (squareKernel_smooth _ baseKernel_smooth)

theorem chiTest_apply (x : ℝ) : chiTest x = (chi x:ℂ) := by rw [chiTest,kernelTest_apply,squareKernel_inverse]; rfl
theorem chiTest_band : tsupport (𝓕 (chiTest : ℝ → ℂ)) ⊆ Icc (-1:ℝ) 1 := by
  simpa only [show (1/2:ℝ)+1/2=1 by norm_num] using! kernelTest_band (squareKernel baseKernel) (squareKernel_smooth _ baseKernel_smooth)

theorem modulation_norm_sub_one (t x : ℝ) : ‖modulation t x - 1‖ ≤ 2*Real.pi*|t| * |x| := by
  have hb := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v _ => (modulation_derivative t v).hasDerivWithinAt) (C := 2*Real.pi*|t|)
    (fun v _ => by simp [norm_mul,norm_slope]) (mem_univ (0:ℝ)) (mem_univ x)
  have hswap : modulation x t = modulation t x := by
    unfold modulation; rw [show 2*Real.pi*x*t = 2*Real.pi*t*x by ring]
  simpa only [hswap, show modulation 0 t = 1 by simp [modulation], sub_zero,Real.norm_eq_abs] using hb

theorem kernel_error (K : Kernel γ) (hγ : 0 ≤ γ) (x : ℝ) :
    ‖inverse K.density x-1‖ ≤ 2*Real.pi*γ*|x| := by
  let C := 2*Real.pi*γ*|x|
  have hi : Integrable (fun t => (K.density t : ℂ)) := K.integrable.ofReal
  have him : Integrable (fun t => modulation t x * (K.density t:ℂ)) := by
    simpa only [mul_comm] using W8.integrable_wave K.integrable x
  have hI : (∫ t, (K.density t:ℂ)) = 1 := by rw [integral_complex_ofReal,K.mass,Complex.ofReal_one]
  unfold inverse
  rw [← hI,←integral_sub him hi]
  apply (norm_integral_le_integral_norm _).trans
  have ht (t : ℝ) : ‖modulation t x*(K.density t:ℂ)-(K.density t:ℂ)‖ ≤ C*K.density t := by
    by_cases hz : K.density t = 0
    · simp [hz]
    have ht' := abs_le.mpr (K.support hz)
    rw [← sub_one_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (K.nonneg t)]
    apply mul_le_mul_of_nonneg_right _ (K.nonneg t)
    exact (modulation_norm_sub_one t x).trans (by unfold C; gcongr)
  have h := integral_mono (him.sub hi).norm (K.integrable.const_mul C) ht
  simpa only [integral_const_mul,K.mass,mul_one] using! h

theorem chi_error (x : ℝ) : |1-chi x| ≤ 2*Real.pi*|x| := by
  have h := kernel_error (squareKernel baseKernel) (by norm_num) x
  rw [squareKernel_inverse] at h
  change ‖(chi x : ℂ)-1‖ ≤ _ at h
  rw [← Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm] at h
  simpa only [show (1/2:ℝ)+1/2=1 by norm_num,mul_one] using h

/-- Normalization to a probability density leaves the exact physical sinc factor. -/
def windowKernel (K : Kernel γ) (r : ℝ) (hr : 0<r) : Kernel (r+γ) where
  density := fun x => window K r x /(2*r)
  integrable := (window_integrable K r).div_const _
  nonneg := fun x => div_nonneg (window_nonneg K r x) (by positivity)
  even := fun x => by rw [window_even]
  support := fun x hx => by
    have hp : window K r x ≠ 0 := fun h => hx (by simp [h])
    have h := window_support K r (subset_tsupport _ hp)
    exact ⟨by linarith [h.1],h.2⟩
  mass := by rw [integral_div,window_integral K r hr.le,div_self (by positivity)]

theorem windowKernel_smooth (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density) (r : ℝ) (hr : 0<r) :
    ContDiff ℝ ∞ (windowKernel K r hr).density := (window_smooth K hs r).div_const _

theorem windowKernel_inverse (K : Kernel γ) (r : ℝ) (hr : 0<r) (x : ℝ) :
    inverse (windowKernel K r hr).density x = sineKernel (2*r*x) * inverse K.density x := by
  have he : inverse (windowKernel K r hr).density x = inverse (window K r) x / ((2*r:ℝ):ℂ) := by
    simp only [inverse,windowKernel,Complex.ofReal_div,← mul_div_assoc,integral_div]
  rw [he,inverse_window,inverse_box hr]
  have hne : ((2*r : ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2*r:ℝ) ≠ 0)
  apply (div_eq_iff hne).2
  ring

/-- Physical function S(2rx)^2 χ(ax), bundled with its Schwartz proof. -/
def sincSquareTaper (r a : ℝ) (hr : 0<r) (ha : 0<a) : SchwartzMap ℝ ℂ :=
  let K := scaleKernel baseKernel a ha
  let W := windowKernel K r hr
  kernelTest (squareKernel W) (squareKernel_smooth _ (windowKernel_smooth K (scaleKernel_smooth baseKernel baseKernel_smooth a ha) r hr))

theorem sincSquareTaper_apply (r a : ℝ) (hr : 0<r) (ha : 0<a) (x : ℝ) :
    sincSquareTaper r a hr ha x = ((sineKernel (2*r*x)^2 * chi (a*x) : ℝ):ℂ) := by
  simp only [sincSquareTaper,kernelTest_apply,squareKernel_inverse,windowKernel_inverse,inverse_scaleKernel,
    chi,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,Complex.ofReal_mul]

theorem sincSquareTaper_band (r a : ℝ) (hr : 0<r) (ha : 0<a) :
    tsupport (𝓕 ((sincSquareTaper r a hr ha) : ℝ → ℂ)) ⊆ Icc (-(2*r+a)) (2*r+a) := by
  unfold sincSquareTaper
  convert kernelTest_band _ _ using 2 <;> ring

#print axioms sincSquareTaper_band
#print axioms chiTest_band
#print axioms chi_error
#print axioms windowKernel_inverse
end Work2.Cutoffs
