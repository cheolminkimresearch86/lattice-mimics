module

public import Work2.W8CutoffEnvelope
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-! Explicit finite-test taper of Appendix A. It is the squared inverse transform of
the normalized bump `exp[-1/(1-4x²)]`, extended by zero. -/
open MeasureTheory Set Filter
open scoped Convolution ContDiff FourierTransform Topology
noncomputable section
namespace Work2.Cutoffs

def explicitBump (x : ℝ) := expNegInvGlue (1-4*x^2)

theorem explicitBump_smooth : ContDiff ℝ ∞ explicitBump :=
  expNegInvGlue.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun x : ℝ => 1-4*x^2))

theorem explicitBump_support : Function.support explicitBump ⊆ Icc (-(1/2):ℝ) (1/2) := by
  intro x hx
  have h : 0 < 1-4*x^2 := by
    by_contra! h;exact hx (expNegInvGlue.zero_of_nonpos h)
  constructor
  · by_contra! ht
    nlinarith [mul_self_lt_mul_self (show (0:ℝ) ≤ 1/2 by norm_num) (show 1/2 < -x by linarith)]
  · by_contra! ht
    nlinarith [mul_self_lt_mul_self (show (0:ℝ) ≤ 1/2 by norm_num) ht]

theorem explicitBump_compact : HasCompactSupport explicitBump :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal explicitBump_support isClosed_Icc)

theorem explicitBump_integrable : Integrable explicitBump :=
  explicitBump_smooth.continuous.integrable_of_hasCompactSupport explicitBump_compact

theorem explicitBump_mass_lower : Real.exp (-(4/3:ℝ))/2 ≤ ∫ x, explicitBump x := by
  let J := Icc (-(1/4):ℝ) (1/4)
  have h (x : ℝ) (hx : x ∈ J) : Real.exp (-(4/3:ℝ)) ≤ explicitBump x := by
    obtain ⟨hl,hr⟩ := hx
    have h₁ : x^2 ≤ (1/4:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)]
    have h₂ : 0 < 1-4*x^2 := by linarith
    rw [explicitBump,expNegInvGlue,if_neg (not_le.mpr h₂),Real.exp_le_exp]
    have hi := (one_div_le_one_div_of_le (by norm_num : 0 < (3/4:ℝ)) (show 3/4 ≤ 1-4*x^2 by linarith))
    simp only [one_div] at hi; linarith
  have hA := setIntegral_mono_on (μ := (volume:Measure ℝ)) (s := J)
    (f := fun _ : ℝ => Real.exp (-(4/3:ℝ))) (g := explicitBump)
    (integrableOn_const measure_Icc_lt_top.ne) explicitBump_integrable.integrableOn measurableSet_Icc h
  have hB := setIntegral_le_integral (s := J) explicitBump_integrable (ae_of_all _ (fun x => expNegInvGlue.nonneg _))
  have hV : volume.real J = 1/2 := by norm_num [J,measureReal_def,Real.volume_Icc]
  rw [setIntegral_const,hV,smul_eq_mul] at hA
  linarith

theorem explicitBump_mass_pos : 0 < ∫ x, explicitBump x :=
  lt_of_lt_of_le (by positivity) explicitBump_mass_lower

def baseKernel : Kernel (1/2) where
  density := fun x => explicitBump x / ∫ t, explicitBump t
  integrable := explicitBump_integrable.div_const _
  nonneg := fun x => div_nonneg (expNegInvGlue.nonneg _) explicitBump_mass_pos.le
  even := fun x => by simp [explicitBump]
  support := fun x hx => explicitBump_support (fun h => hx (by simp [h]))
  mass := by rw [integral_div,div_self explicitBump_mass_pos.ne']

theorem baseKernel_smooth : ContDiff ℝ ∞ baseKernel.density := explicitBump_smooth.div_const _

def scaleKernel {γ : ℝ} (K : Kernel γ) (a : ℝ) (ha : 0<a) : Kernel (a*γ) where
  density := fun x => a⁻¹*K.density (x/a)
  integrable := (K.integrable.comp_div ha.ne').const_mul _
  nonneg := fun x => mul_nonneg (inv_nonneg.mpr ha.le) (K.nonneg _)
  even := fun x => by rw [neg_div,K.even]
  support := by
    intro x hx
    have h' : K.density (x/a) ≠ 0 := fun h => hx (by simp [h])
    have hh := K.support h'
    exact ⟨by nlinarith [(le_div_iff₀ ha).1 hh.1], by nlinarith [(div_le_iff₀ ha).1 hh.2]⟩
  mass := by rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos ha,K.mass,smul_eq_mul,mul_one,inv_mul_cancel₀ ha.ne']

theorem scaleKernel_smooth {γ : ℝ} (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density) (a : ℝ) (ha : 0<a) :
    ContDiff ℝ ∞ (scaleKernel K a ha).density := contDiff_const.mul (hs.comp (contDiff_id.div_const a))

theorem inverse_scaleKernel {γ : ℝ} (K : Kernel γ) (a : ℝ) (ha : 0<a) (x : ℝ) :
    inverse (scaleKernel K a ha).density x = inverse K.density (a*x) := by
  let H (t : ℝ) := modulation t (a*x) * (K.density t : ℂ)
  have he (t : ℝ) : modulation t x * ((scaleKernel K a ha).density t:ℂ) = (a⁻¹:ℝ) • H (t/a) := by
    have hm : modulation (t/a) (a*x) = modulation t x := by
      have hh : 2*Real.pi*(t/a)*(a*x) = 2*Real.pi*t*x := by field_simp <;> ring
      unfold modulation;rw [hh]
    dsimp only [H,scaleKernel]
    rw [hm,Complex.real_smul]
    push_cast;ring
  simp only [inverse,he,integral_smul,Measure.integral_comp_div,abs_of_pos ha,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  rfl

theorem kernel_inverse_real {γ : ℝ} (K : Kernel γ) (x : ℝ) : star (inverse K.density x)=inverse K.density x := by
  change (starRingEnd ℂ) _ = _
  unfold inverse
  rw [← integral_conj,← integral_neg_eq_self (fun t => modulation t x*(K.density t:ℂ))]
  apply integral_congr_ae;apply ae_of_all;intro t
  simp [modulation,← Complex.exp_conj,K.even,Complex.conj_ofNat]

def squareKernel {γ : ℝ} (K : Kernel γ) : Kernel (γ+γ) where
  density := K.density ⋆ K.density
  integrable := K.integrable.integrable_convolution _ K.integrable
  nonneg := fun x => integral_nonneg (fun t => mul_nonneg (K.nonneg t) (K.nonneg (x-t)))
  even := by
    intro x
    simp only [convolution_def,ContinuousLinearMap.lsmul_apply,smul_eq_mul]
    rw [← integral_neg_eq_self (fun t => K.density t*K.density (-x-t))]
    apply integral_congr_ae;apply ae_of_all;intro t
    simp only [K.even,show -x- -t = -(x-t) by ring]
  support := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx
    obtain ⟨l,r⟩ := K.support hu
    obtain ⟨l',r'⟩ := K.support hv
    change -(γ+γ) ≤ u+v ∧ u+v ≤ γ+γ
    exact ⟨by linarith,by linarith⟩
  mass := by rw [integral_convolution _ K.integrable K.integrable,K.mass];simp

theorem squareKernel_smooth {γ : ℝ} (K : Kernel γ) (hs : ContDiff ℝ ∞ K.density) :
    ContDiff ℝ ∞ (squareKernel K).density := by
  have hc : HasCompactSupport K.density := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal K.support isClosed_Icc)
  exact hc.contDiff_convolution_right _ K.integrable.locallyIntegrable hs

theorem squareKernel_inverse {γ : ℝ} (K : Kernel γ) (x : ℝ) :
    inverse (squareKernel K).density x = ((‖inverse K.density x‖^2:ℝ):ℂ) := by
  rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  change _ = star (inverse K.density x)*inverse K.density x
  rw [kernel_inverse_real]
  exact inverse_convolution K.integrable K.integrable x

def chi (x : ℝ) : ℝ := ‖inverse baseKernel.density x‖^2

theorem chi_nonneg (x : ℝ) : 0≤chi x := sq_nonneg _
theorem chi_le_one (x : ℝ) : chi x≤1 := by
  exact pow_le_one₀ (norm_nonneg _) (norm_inverse_kernel_le_one baseKernel x)
theorem chi_zero : chi 0 = 1 := by
  norm_num [chi,inverse_zero,integral_complex_ofReal,baseKernel.mass]

#print axioms explicitBump_mass_lower
#print axioms baseKernel_smooth
#print axioms squareKernel_inverse
#print axioms chi_zero
end Work2.Cutoffs
