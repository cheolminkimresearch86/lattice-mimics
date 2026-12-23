module
public import Mimics.RayGrowth
@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology Finset
namespace Mimics.Rays
open Endpoint
set_option maxHeartbeats 1600000
variable {x y a b c d L A w : ℝ}
variable {N n K : ℕ} {ρ : ℝ} {S : Finset ℤ} {i j : ℤ}
variable {u v : ℕ → ℝ}

open scoped FourierTransform
def freq (t : ℝ) : ℂ := ((2*π*t:ℝ):ℂ) * Complex.I
def osc (t : ℝ) (z : ℂ) := Complex.exp (freq t * z)
def liftFourier (g : ℝ → ℂ) (z : ℂ) := ∫ t, osc t z * g t

theorem osc_norm (t : ℝ) (z : ℂ) : ‖osc t z‖ = exp (-(2*π*t)*z.im) := by
  rw [osc,Complex.norm_exp]
  congr 1
  simp [freq,Complex.mul_re,Complex.mul_im]

theorem freq_norm (t : ℝ) : ‖freq t‖ = 2*π*|t| := by
  rw [freq,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by positivity : (0:ℝ)<2*π)]

theorem osc_bound (ht : |x| ≤ b) (z : ℂ) :
    ‖osc x z‖ ≤ exp (2*π*b*|z.im|) := by
  rw [osc_norm]
  apply exp_le_exp.mpr
  apply (le_abs_self _).trans
  rw [abs_mul,abs_neg,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2*π)]
  gcongr

theorem osc_real (g : SchwartzMap ℝ ℂ) (x : ℝ) :
    liftFourier g (x:ℂ) = 𝓕⁻ g x := by
  rw [liftFourier,SchwartzMap.fourierInv_coe,Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  rw [smul_eq_mul]
  unfold osc freq
  congr 2
  push_cast
  ring

variable {g : SchwartzMap ℝ ℂ}

theorem lift_integrable (hg : ∀ x, b < |x| → g x = 0) (z : ℂ) :
    Integrable (fun t => osc t z * g t) := by
  refine (g.integrable.norm.const_mul (exp (2*π*b*|z.im|))).mono'
    (Continuous.aestronglyMeasurable (by unfold osc freq;fun_prop)) ?_
  filter_upwards with t
  rw [norm_mul]
  rcases le_or_gt |t| b with ht|ht
  · exact mul_le_mul_of_nonneg_right (osc_bound ht _) (norm_nonneg _)
  simp [hg t ht]

theorem lift_control (hg : ∀ x, b < |x| → g x = 0) (z : ℂ) :
    ‖liftFourier g z‖ ≤ (∫ t, ‖g t‖) * exp (2*π*b*|z.im|) := by
  rw [liftFourier,←integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (lift_integrable hg z).norm (g.integrable.norm.mul_const _)
  intro x
  dsimp only
  rw [norm_mul,mul_comm ‖g x‖]
  rcases le_or_gt |x| b with ht|ht
  · exact mul_le_mul_of_nonneg_right (osc_bound ht _) (norm_nonneg _)
  simp [hg x ht]

theorem lift_holo (hb : 0 ≤ b) (hg : ∀ x, b < |x| → g x = 0) :
    Differentiable ℂ (liftFourier g) := by
  intro z
  let D (u : ℂ) (t : ℝ) := osc t u * freq t * g t
  let C := exp (2*π*b*(‖z‖+1)) * (2*π*b)
  have hB : ∀ᵐ t : ℝ, ∀ u ∈ Metric.ball z 1, ‖D u t‖ ≤ C * ‖g t‖ := by
    filter_upwards with t
    intro u hu
    unfold D
    rw [norm_mul,norm_mul,freq_norm]
    rcases le_or_gt |t| b with ht|ht
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (mul_le_mul_of_nonneg_right (osc_bound ht u) (by positivity)).trans
      have hu' : |u.im| ≤ ‖z‖+1 := (Complex.abs_im_le_norm u).trans (by
        linarith [norm_sub_norm_le u z,show ‖u-z‖ < 1 by rwa [←dist_eq_norm,←Metric.mem_ball]])
      unfold C
      gcongr
    simp [hg t ht]
  have hD : ∀ᵐ t : ℝ, ∀ u ∈ Metric.ball z 1,
      HasDerivAt (fun w => osc t w * g t) (D u t) u := by
    filter_upwards with t
    intro u _
    simpa only [D,osc,mul_one] using (((hasDerivAt_id' u).const_mul (freq t)).cexp.mul_const (g t))
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun z t => osc t z * g t) (F':=D) (Metric.ball_mem_nhds z one_pos)
    (Eventually.of_forall fun u => (lift_integrable hg u).aestronglyMeasurable)
    (lift_integrable hg z) (Continuous.aestronglyMeasurable (by unfold D osc freq;fun_prop))
    hB (g.integrable.norm.const_mul C) hD
  exact he.2.differentiableAt

theorem analytic_eq {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (he : ∀ x : ℝ, f x = g x) : f = g := by
  have h0 : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.mpr ht
  exact AnalyticOnNhd.eq_of_frequently_eq (fun x _ => hf.analyticAt x)
    (fun x _ => hg.analyticAt x) (h0.frequently (Eventually.of_forall he).frequently)

theorem extend_width {f : ℝ → ℂ} (hb : 0 ≤ b) (hf : Hole.Width b f) :
    ∃ (F : ℂ → ℂ) (C : ℝ), Differentiable ℂ F ∧ (∀ t : ℝ, F t = f t) ∧ 0 < C ∧
      ∀ z, ‖F z‖ ≤ C * exp (2*π*b*|z.im|) := by
  obtain ⟨g,hg,hb'⟩ := hf
  have hh : 0 ≤ ∫ t, ‖𝓕 g t‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨_,(∫ t, ‖𝓕 g t‖)+1,lift_holo hb hb',?_,by linarith,?_⟩
  · intro t
    rw [osc_real,FourierTransform.fourierInv_fourier_eq,hg]
  exact fun z => (lift_control hb' z).trans
    (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)
end Mimics.Rays
