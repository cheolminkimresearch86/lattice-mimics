module
public import Revision.FixedLimit
public import Mimics.RaySchwartz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Analysis.Complex.LocallyUniformLimit
@[expose] public section
noncomputable section
open Real Filter Topology
namespace Mimics.Pattern.FixedRadius
set_option maxHeartbeats 1200000

/-- The power series uses the square of the argument, so no branch is selected. -/
def squareCos (w : ℂ) := ∑' n : ℕ, (-1:ℂ)^n * w^n / ((2*n).factorial:ℂ)

theorem square_cos (w : ℂ) : squareCos (w^2) = Complex.cos w := by
  simp only [squareCos,Complex.cos_eq_tsum,pow_mul]

theorem entire_square : Differentiable ℂ squareCos := by
  intro z
  let r := ‖z‖+1
  have hr : 0 < r := by unfold r;positivity
  let F (n : ℕ) (w : ℂ) := (-1:ℂ)^n * w^n / ((2*n).factorial:ℂ)
  have hd (n : ℕ) : DifferentiableOn ℂ (F n) (Metric.ball (0:ℂ) r) := by
    unfold F;fun_prop
  have h := Complex.differentiableOn_tsum_of_summable_norm
    (Real.hasSum_cosh (√r)).summable hd Metric.isOpen_ball
  refine (h ?_).differentiableAt (Metric.isOpen_ball.mem_nhds (x:=z) ?_)
  · intro n w hw
    have hh : ‖w‖ < r := by simpa [Metric.mem_ball] using hw
    simp only [F,norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      Complex.norm_natCast,pow_mul,sq_sqrt hr.le]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hh.le _) (by positivity)
  · simp [Metric.mem_ball,r]

def extension (R γ : ℝ) (z : ℂ) := squareCos ((γ:ℂ)^2*(z^2-(R:ℂ)^2))

theorem entire (R γ : ℝ) : Differentiable ℂ (extension R γ) :=
  entire_square.comp (by fun_prop : Differentiable ℂ fun z => (γ:ℂ)^2*(z^2-(R:ℂ)^2))

theorem extension_real {γ : ℝ} (hγ : 0 ≤ γ) (R x : ℝ) :
    extension R γ x = (limit R γ x:ℂ) := by
  unfold extension
  rcases le_total (R^2) (x^2) with h|h
  · rw [exterior hγ h,Complex.ofReal_cos,← square_cos,← Complex.ofReal_pow (γ*√(x^2-R^2)),mul_pow,
      sq_sqrt (sub_nonneg.mpr h)]
    push_cast;rfl
  · rw [interior hγ h,Complex.ofReal_cosh,← Complex.cos_mul_I,← square_cos,
      mul_pow,Complex.I_sq,←Complex.ofReal_pow (γ*√(R^2-x^2)),mul_pow,sq_sqrt (sub_nonneg.mpr h)]
    push_cast
    congr 1
    ring
end Mimics.Pattern.FixedRadius
