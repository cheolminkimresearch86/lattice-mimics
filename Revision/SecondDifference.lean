module
public import Revision.FourthSign
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
noncomputable section
open Set MeasureTheory
namespace Mimics.Seven.Sign
set_option maxHeartbeats 900000

/-- Supplement, sign refinement. The interval hypotheses keep the stencil off the poles. -/
theorem double_integral {M u : ℝ} {f g q : ℝ → ℝ}
    (h1 : D M f g) (h2 : D M g q) (hc : ContinuousOn q (Ioo 0 M))
    (hl : 2 < u) (hr : u+2 < M) :
    f (u+2)+f (u-2)-f (u+1)-f (u-1) =
      ∫ v in (1:ℝ)..2, ∫ w in -v..v, q (u+w) := by
  have h (v : ℝ) (hv : v ∈ uIcc (1:ℝ) 2) : u+v ∈ Ioo 0 M ∧ u-v ∈ Ioo 0 M := by
    rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hv
    obtain ⟨a,b⟩ := hv
    constructor <;> constructor <;> linarith
  have hin (v : ℝ) (hv : v ∈ uIcc (1:ℝ) 2) :
      (∫ w in -v..v, q (u+w)) = g (u+v)-g (u-v) := by
    have he (w : ℝ) (hw : w ∈ uIcc (-v) v) : u+w ∈ Ioo 0 M := by
      rw [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hv
      rw [uIcc_of_le (by linarith [hv.1] : -v ≤ v)] at hw
      constructor <;> linarith [hv.2,hw.1,hw.2]
    have hd (w : ℝ) (hw : w ∈ uIcc (-v) v) :
        HasDerivAt (fun z => g (u+z)) (q (u+w)) w := by
      simpa only [mul_one] using! (h2 _ (he w hw)).comp w ((hasDerivAt_id' w).const_add u)
    have hh : ContinuousOn (fun w => q (u+w)) (uIcc (-v) v) :=
      hc.comp (continuous_const.add continuous_id).continuousOn (fun w hw => he w hw)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hh.intervalIntegrable,sub_eq_add_neg u v]
  have hd (v : ℝ) (hv : v ∈ uIcc (1:ℝ) 2) :
      HasDerivAt (fun w => f (u+w)+f (u-w)) (g (u+v)-g (u-v)) v := by
    have a := (h1 _ (h v hv).1).comp v ((hasDerivAt_id' v).const_add u)
    have b := (h1 _ (h v hv).2).comp v ((hasDerivAt_id' v).const_sub u)
    simpa only [mul_one,mul_neg, sub_eq_add_neg] using! a.add b
  have hg : ContinuousOn g (Ioo 0 M) := fun x hx => (h2 _ hx).continuousAt.continuousWithinAt
  have hh : ContinuousOn (fun v => g (u+v)-g (u-v)) (uIcc (1:ℝ) 2) :=
    (hg.comp (continuous_const.add continuous_id).continuousOn (fun v hv => (h v hv).1)).sub
      (hg.comp (continuous_const.sub continuous_id).continuousOn (fun v hv => (h v hv).2))
  rw [intervalIntegral.integral_congr hin,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hh.intervalIntegrable]
  ring
end Mimics.Seven.Sign
