module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Revision.Chebyshev
@[expose] public section
noncomputable section
open Real Filter Topology
namespace Mimics.Pattern.FixedRadius
set_option maxHeartbeats 1000000

theorem angle_scale {f : ℝ → ℝ} (hf : HasDerivAt f 1 0) (h0 : f 0 = 0)
    {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hx : Tendsto (fun m : ℕ => (m:ℝ)^2 * u m) atTop (𝓝 (x/2))) :
    Tendsto (fun m : ℕ => (m:ℝ)*(2*f (√(u m/2)))) atTop (𝓝 (√x)) := by
  have hh : Tendsto (fun m : ℕ => √(u m/2)) atTop (𝓝 0) := by
    simpa using (hu.div_const 2).sqrt
  have ht : Tendsto (fun m : ℕ => (m:ℝ)*√(u m/2)) atTop (𝓝 (√(x/2/2))) := by
    apply (hx.div_const 2).sqrt.congr'
    filter_upwards with m
    rw [mul_div_assoc,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
  have h := (linear_scale hf h0 hh ht).const_mul 2
  have hs : 2*√(x/2/2) = √x := by
    rw [show x/2/2 = (1/2:ℝ)^2*x by ring,sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num)]
    ring
  rw [hs] at h
  apply h.congr'
  filter_upwards with m
  ring

/-- Pointwise convergence, including both turning points. R stays fixed. -/
theorem pointwise (R γ x : ℝ) :
    Tendsto (fun m => approx R γ m x) atTop (𝓝 (limit R γ x)) := by
  have h : Tendsto (fun m => argument R γ m x) atTop (𝓝 1) := by
    simpa only [div_one] using! (cos_large (γ*x)).div (cos_large (γ*R)) one_ne_zero
  have hs : HasDerivAt arcsin 1 0 := by
    simpa using hasDerivAt_arcsin (x:=0) (by norm_num) (by norm_num)
  have ht : HasDerivAt arsinh 1 0 := by simpa using hasDerivAt_arsinh 0
  have hl : Tendsto (fun m => 1-argument R γ m x) atTop (𝓝 0) := by
    simpa using h.const_sub 1
  have hr : Tendsto (fun m => argument R γ m x-1) atTop (𝓝 0) := by
    simpa using h.sub_const 1
  have hb := scaled_argument R γ x
  have ha : Tendsto (fun m : ℕ => (m:ℝ)^2*(1-argument R γ m x))
      atTop (𝓝 (((γ*x)^2-(γ*R)^2)/2)) := by
    simpa only [←neg_div,neg_sub,← mul_neg] using hb.neg
  have hi := continuous_cos.continuousAt.tendsto.comp (angle_scale hs arcsin_zero hl ha)
  have ho := continuous_cosh.continuousAt.tendsto.comp (angle_scale ht arsinh_zero hr hb)
  apply ((hi.add ho).sub_const 1).congr'
  filter_upwards [h.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 1))] with m hm
  exact (both_branches m hm.le).symm

theorem exterior {R γ x : ℝ} (hγ : 0 ≤ γ) (h : R^2 ≤ x^2) :
    limit R γ x = cos (γ*√(x^2-R^2)) := by
  rw [limit,mul_pow,mul_pow,← mul_sub,← mul_sub,sqrt_eq_zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h)),
    sqrt_mul (sq_nonneg _),sqrt_sq hγ,cosh_zero,add_sub_cancel_right]

theorem interior {R γ x : ℝ} (hγ : 0 ≤ γ) (h : x^2 ≤ R^2) :
    limit R γ x = cosh (γ*√(R^2-x^2)) := by
  rw [limit,mul_pow,mul_pow,← mul_sub,← mul_sub,sqrt_eq_zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr h)),
    sqrt_mul (sq_nonneg _),sqrt_sq hγ,cos_zero];ring

theorem eventual_envelope (R γ : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, |approx R γ m x| ≤ approx R γ m 0 := by
  filter_upwards [(cos_large (γ*R)).eventually (lt_mem_nhds zero_lt_one)] with m hm x
  unfold approx argument
  rw [mul_zero,zero_div,cos_zero]
  apply envelope
  · exact (one_le_div hm).mpr (cos_le_one _)
  · rw [abs_div,abs_of_pos hm]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) hm.le

def ceiling (R γ : ℝ) := cosh (γ*R)+1
theorem uniform_ceiling (R γ : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ x : ℝ, |approx R γ m x| ≤ ceiling R γ := by
  have he : limit R γ 0 < ceiling R γ := by
    simp only [limit,ceiling,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero,zero_sub,
      sqrt_eq_zero_of_nonpos (neg_nonpos.mpr (sq_nonneg _)),cos_zero,sqrt_sq_eq_abs,cosh_abs]
    linarith
  filter_upwards [eventual_envelope R γ,(pointwise R γ 0).eventually (gt_mem_nhds he)]
    with m hm he' x
  exact (hm x).trans he'.le

theorem limit_bound (R γ x : ℝ) : |limit R γ x| ≤ ceiling R γ :=
  le_of_tendsto (pointwise R γ x).abs ((uniform_ceiling R γ).mono fun _ h => h x)
end Mimics.Pattern.FixedRadius
