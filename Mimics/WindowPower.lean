module

public import Mimics.GuardEnvelope
public import Mimics.HoleFactors

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Topology Work2.Model
open scoped ENNReal
namespace Mimics.Pattern
open Real Work2 Work2.Cutoffs
variable {n p t : ℕ} {x y u b : ℝ}
open scoped ContDiff FourierTransform
open Hole
variable {a d r : ℝ} {f : ℝ → ℂ}

theorem iter_window (hr : 0 < r) (hb : 0 < b) (n : ℕ) :
    ∃ K : Work2.Cutoffs.Kernel (b*(1/2)+n*r), ContDiff ℝ ∞ K.density ∧
      ∀ x, inverse K.density x =
        (sineKernel (2*r*x):ℂ)^n * inverse baseKernel.density (b*x) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact ⟨scaleKernel baseKernel b hb,scaleKernel_smooth _ baseKernel_smooth b hb,
      fun x => by rw [inverse_scaleKernel,pow_zero,one_mul]⟩
  | succ n ih =>
    obtain ⟨K,hs,he⟩ := ih
    rw [show b*(1/2)+((n+1:ℕ):ℝ)*r = r+(b*(1/2)+n*r) by push_cast;ring]
    refine ⟨windowKernel K r hr,windowKernel_smooth K hs r hr,fun x => ?_⟩
    rw [windowKernel_inverse,he,pow_succ']
    ring

theorem power_width (hr : 0 < r) (hb : 0 < b) (n : ℕ) :
    Width (b+2*n*r) (fun x => ((sineKernel (2*r*x)^(2*n) * chi (b*x) : ℝ):ℂ)) := by
  obtain ⟨K,hs,he⟩ := iter_window hr hb n
  have h := squareKernel_smooth K hs
  refine ⟨kernelTest (squareKernel K) h,fun x => ?_,fun ξ hx => ?_⟩
  · rw [kernelTest_apply,squareKernel_inverse,he,norm_mul,norm_pow,Complex.norm_real,
        norm_eq_abs,mul_pow,←pow_mul,mul_comm n 2]
    simp only [chi,pow_mul,sq_abs]
  · rw [SchwartzMap.fourier_coe]
    by_contra hn
    have hu := kernelTest_band _ h (subset_tsupport _ (show ξ ∈ Function.support _ from hn))
    linarith [abs_le.mpr hu]

end Mimics.Pattern
