module
public import Mimics.AnchorGap
public import Mimics.SmoothChord
public import Mimics.CycleLimit
public import Mimics.GreenSymbol
public import Work2.W8KernelDecay

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset Real Work2 Mimics.HalfTest
open scoped FourierTransform ContDiff
namespace Mimics.Coupling.Derivative
set_option maxHeartbeats 1000000

theorem sine_smooth : ContDiff ℝ ∞ sineKernel := by
  have hs : ContDiff ℝ ∞ sinc := by
    rw [sinc_eq_dslope,← contDiffOn_univ]
    exact (analyticOn_sin.dslope (univ_mem (f:=𝓝 0))).contDiffOn uniqueDiffOn_univ
  rw [show sineKernel = fun y => sinc (π*y) by funext y; exact (Cycle.sinc_work y).symm]
  exact hs.comp (contDiff_const.mul contDiff_id)

theorem old_smooth : ContDiff ℝ ∞ Coupling.pulse :=
  sine_smooth.mul (Complex.reCLM.contDiff.comp ((Pattern.osc_smooth 20).mul (kernel.smooth ⊤)))

theorem sine_slope (y : ℝ) : |deriv sineKernel y| ≤ π := by
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' pi_pos.le
  filter_upwards with x
  rw [← Cycle.sinc_work,← Cycle.sinc_work,Real.norm_eq_abs,Real.norm_eq_abs]
  have he := Endpoint.sinc_lip (π*x) (π*y)
  rw [←mul_sub,abs_mul,abs_of_pos pi_pos] at he
  exact he

def kPrime : SchwartzMap ℝ ℂ := SchwartzMap.derivCLM ℝ ℂ kernel
def coeff := π + ‖Work2.Cutoffs.slope 20‖

theorem coeff_nn : 0 ≤ coeff := by unfold coeff;positivity

theorem derivative_major (x : ℝ) :
    |deriv Coupling.pulse x| ≤ coeff*‖kernel x‖ + ‖kPrime x‖ := by
  have hk : HasDerivAt (⇑kernel) (kPrime x) x := by
    rw [kPrime,SchwartzMap.derivCLM_apply]
    exact (kernel.differentiableAt).hasDerivAt
  have ho := (Work2.Cutoffs.modulation_derivative 20 x).mul hk
  have hc := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ho
  have hd := ((sine_smooth.differentiable (by simp) x).hasDerivAt.mul hc).deriv
  change deriv Coupling.pulse x = _ at hd
  rw [hd]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h1 : |(modulation x 20 * kernel x).re| ≤ ‖kernel x‖ := by
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,norm_modulation,one_mul])
  have h2 : |((Work2.Cutoffs.slope 20 * modulation x 20) * kernel x +
      modulation x 20 * kPrime x).re| ≤ ‖Work2.Cutoffs.slope 20‖*‖kernel x‖ + ‖kPrime x‖ := by
    refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    simp
  unfold coeff
  rw [add_mul,add_assoc]
  exact add_le_add (mul_le_mul (sine_slope x) h1 (abs_nonneg _) pi_pos.le)
    ((mul_le_of_le_one_left (abs_nonneg _) (abs_sineKernel_le_one _)).trans h2)

def phi (x : ℝ) := Coupling.pulse x / Coupling.pulse 0
def pulse (x : ℝ) := deriv Coupling.pulse x / Coupling.pulse 0

theorem phi_diff (x : ℝ) : HasDerivAt phi (pulse x) x :=
  ((old_smooth.differentiable (by simp) x).hasDerivAt.div_const _)

theorem phi_grid (j : ℤ) : phi j = if j = 0 then 1 else 0 := by
  by_cases hj : j = 0
  · simp [phi,hj,pulse_origin.ne']
  · simp [phi,hj,pulse_integer hj]

theorem pulse_cont : Continuous pulse :=
  (old_smooth.continuous_deriv (by simp)).div_const _

theorem weighted_norm (f : SchwartzMap ℝ ℂ) (n : ℕ) :
    Integrable (fun y : ℝ => (1+‖y‖)^n * ‖f y‖) := by
  have he : (fun y : ℝ => (1+‖y‖)^n * ‖f y‖) =
      fun y => ∑ k ∈ range (n+1), (‖y‖^k * ‖f y‖) * (n.choose k:ℝ) := by
    funext y
    rw [add_comm,add_pow,sum_mul]
    simp only [one_pow,mul_one]
    exact sum_congr rfl fun k _ => mul_right_comm _ _ _
  rw [he]
  exact integrable_finsetSum _ fun k _ => (f.integrable_pow_mul volume k).mul_const _

theorem weighted_int (n : ℕ) : Integrable (fun y : ℝ => (1+‖y‖)^n * |pulse y|) := by
  have h := (((weighted_norm kernel n).const_mul coeff).add
    (weighted_norm kPrime n)).div_const (Coupling.pulse 0)
  apply h.mono' ((by fun_prop : Continuous (fun y : ℝ => (1+‖y‖)^n)).mul
    pulse_cont.abs).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.mul_apply,Pi.add_apply]
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1+‖x‖)^n * |pulse x|),
    pulse,abs_div,abs_of_pos pulse_origin,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ pulse_origin.le
  linarith only [mul_le_mul_of_nonneg_left (derivative_major x)
    (show 0 ≤ (1+‖x‖)^n by positivity)]

theorem pulse_int : Integrable pulse := by
  apply (weighted_int 0).mono' pulse_cont.aestronglyMeasurable
  filter_upwards with x; simp [Real.norm_eq_abs]

end Mimics.Coupling.Derivative
