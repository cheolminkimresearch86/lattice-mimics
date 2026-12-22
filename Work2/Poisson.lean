module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
-- L2 port. Limit tactic imports without changing proof bodies.
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Measurability
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Strict-band sampling of a Schwartz anchor on the integer and half lattices. -/
noncomputable section
open MeasureTheory Set SchwartzMap
open scoped FourierTransform
namespace Work2

theorem poisson_integer_strict (f : SchwartzMap ℝ ℂ)
    (hf : tsupport (SchwartzMap.fourierTransformCLM ℝ f) ⊆ Ioo (-1) 1) (x : ℝ) :
    (∑' j : ℤ, f (x+j)) = ∫ t, f t := by
  rw [f.tsum_eq_tsum_fourier, tsum_eq_single 0]
  · simp [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  · intro j hj
    have hn : (j:ℝ) ∉ Ioo (-1:ℝ) 1 := by
      rintro ⟨h₁,h₂⟩
      have h₃ : (-1:ℤ) < j := by exact_mod_cast h₁
      have h₄ : j < 1 := by exact_mod_cast h₂
      omega
    change (SchwartzMap.fourierTransformCLM ℝ f) j * _ = _
    rw [image_eq_zero_of_notMem_tsupport (fun h => hn (hf h)), zero_mul]

def dilateHalf (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (1/2 : ℝ) (by norm_num))) f

theorem dilateHalf_apply (f : SchwartzMap ℝ ℂ) (x : ℝ) : dilateHalf f x = f (x/2) := by
  simp [dilateHalf, div_eq_mul_inv]

theorem fourier_dilateHalf (f : SchwartzMap ℝ ℂ) (u : ℝ) :
    SchwartzMap.fourierTransformCLM ℝ (dilateHalf f) u =
    (2:ℂ) * SchwartzMap.fourierTransformCLM ℝ f (2*u) := by
  simp only [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
    dilateHalf_apply, smul_eq_mul]
  let g (t : ℝ) := Complex.exp (((-2 * Real.pi * t * (2*u) : ℝ):ℂ)*Complex.I) * f t
  have he (t : ℝ) : Complex.exp (((-2 * Real.pi * t * u : ℝ):ℂ)*Complex.I) * f (t/2) =
      g (t * (1/2)) := by
    dsimp [g]
    congr 1
    · congr 2
      congr 1
      ring
    · congr 1
      ring
  simp_rw [he]
  rw [Measure.integral_comp_mul_right]
  norm_num [g, Complex.real_smul]

theorem poisson_half_strict (f : SchwartzMap ℝ ℂ)
    (hf : tsupport (SchwartzMap.fourierTransformCLM ℝ f) ⊆ Ioo (-2) 2) (θ : ℝ) :
    (∑' j : ℤ, f (θ+(j:ℝ)/2)) = 2 * ∫ t, f t := by
  rw [show (fun j : ℤ => f (θ+(j:ℝ)/2)) = fun j : ℤ => dilateHalf f (2*θ+j) by
    funext j; rw [dilateHalf_apply]; congr 1; ring]
  rw [(dilateHalf f).tsum_eq_tsum_fourier, tsum_eq_single 0]
  · simp only [Int.cast_zero, fourier_zero, Pi.one_apply, mul_one]
    change (SchwartzMap.fourierTransformCLM ℝ (dilateHalf f)) 0 = _
    rw [fourier_dilateHalf]
    simp [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  · intro j hj
    have hn : (2*(j:ℝ)) ∉ Ioo (-2:ℝ) 2 := by
      rintro ⟨hl,hr⟩
      have hl' : (-1:ℝ) < j := by linarith
      have hr' : (j:ℝ) < 1 := by linarith
      have hlz : (-1:ℤ) < j := by exact_mod_cast hl'
      have hrz : j < 1 := by exact_mod_cast hr'
      omega
    change (SchwartzMap.fourierTransformCLM ℝ (dilateHalf f)) j * _ = _
    rw [fourier_dilateHalf, image_eq_zero_of_notMem_tsupport (fun h => hn (hf h)), mul_zero, zero_mul]

end Work2
