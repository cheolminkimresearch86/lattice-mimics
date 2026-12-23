module
public import Revision.FixedLimit
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
@[expose] public section
noncomputable section
open Real Filter Topology
namespace Mimics.Pattern.FixedRadius
set_option maxHeartbeats 1300000

theorem cosine_quotient {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |cos u / cos v - (1 + (v^2-u^2)/2)| ≤ 2*(u^4+v^4) := by
  have hs : v^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg v) hv 2
  have hc : 1/2 ≤ cos v := by linarith [(one_sub_sq_div_two_le_cos : 1-v^2/2 ≤ cos v)]
  have hp : 0 < cos v := by linarith
  have h1 := cos_bound hu
  have h2 := cos_bound hv
  rw [Even.pow_abs (by decide : Even 4)] at h1 h2
  have h3 : |(v^2-u^2)/2*(1-cos v)| ≤ (v^2+u^2)/2*(v^2/2) := by
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_nonneg (sub_nonneg.mpr (cos_le_one v))]
    exact mul_le_mul (div_le_div_of_nonneg_right
      (abs_le.mpr ⟨by nlinarith [sq_nonneg u,sq_nonneg v],by nlinarith [sq_nonneg u]⟩)
      (by norm_num)) (by linarith [(one_sub_sq_div_two_le_cos : 1-v^2/2 ≤ cos v)])
      (sub_nonneg.mpr (cos_le_one v)) (by positivity)
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  apply le_trans (b := u^4+v^4)
  · obtain ⟨a,b⟩ := abs_le.mp h1
    obtain ⟨c,d⟩ := abs_le.mp h2
    obtain ⟨e,f⟩ := abs_le.mp h3
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u^2-v^2),sq_nonneg (u^2),sq_nonneg (v^2)]
  · nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ u^4+v^4)]

/-- Explicit fixed-parameter remainder in the Chebyshev argument. -/
theorem quartic_remainder (R γ x : ℝ) :
    ∀ᶠ m : ℕ in atTop,
      |argument R γ m x - (1+γ^2*(R^2-x^2)/(2*(m:ℝ)^2))| ≤
        2*((γ*x)^4+(γ*R)^4)/(m:ℝ)^4 := by
  have h (v : ℝ) : ∀ᶠ m : ℕ in atTop, |v/m| ≤ 1 := by
    have ht : Tendsto (fun m : ℕ => v/m) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact ht.abs.eventually (ge_mem_nhds (by norm_num : |(0:ℝ)| < 1))
  filter_upwards [h (γ*x),h (γ*R),eventually_gt_atTop 0] with m hx hr hm
  have he := cosine_quotient hx hr
  rw [show γ^2*(R^2-x^2)/(2*(m:ℝ)^2) = ((γ*R/m)^2-(γ*x/m)^2)/2 by field_simp,
    show 2*((γ*x)^4+(γ*R)^4)/(m:ℝ)^4 = 2*((γ*x/m)^4+(γ*R/m)^4) by field_simp]
  exact he
end Mimics.Pattern.FixedRadius
