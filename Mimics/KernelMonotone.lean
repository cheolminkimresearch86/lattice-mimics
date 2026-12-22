module

public import Mimics.GainIntegral

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

variable {N n K j k l m D : ℕ} {H ρ c C : ℝ} {S : Finset ℤ}
variable {b e v : ℕ → ℝ}

variable {p q d T : ℝ} {side : Bool} {w : ℕ → ℝ}

theorem tip_continuous (hr : 0 < R) (hne : d ≠ u) : ContinuousAt (inwardGain R d) u := by
  unfold inwardGain gain
  apply continuous_arsinh.continuousAt.comp
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  exact mul_ne_zero hr.ne' (abs_ne_zero.mpr (by dsimp;intro he;apply hne;linarith))

theorem tip_derivative (hd : 0 < d) (hdr : d ≤ R) (hu : u ∈ Set.Ioo 0 (2*R)) (hne : d ≠ u) :
    HasDerivAt (inwardGain R d)
      (-√(d*(2*R-d))/(√(u*(2*R-u))*(u-d))) u := by
  have hh := kernel_deriv (inside_tip hd hdr)
    (show |R-u| < R from abs_lt.mpr ⟨by linarith [hu.2],by linarith [hu.1]⟩) (by intro he;apply hne;linarith)
  convert hh.comp u ((hasDerivAt_id' u).const_sub R) using 1
  · rfl
  rw [show R^2-(R-d)^2=d*(2*R-d) by ring,show R^2-(R-u)^2=u*(2*R-u) by ring,
    show R-d-(R-u)=u-d by ring]
  ring

theorem tip_mono_left (hd : 0 < d) (hdr : d ≤ R) (hp : 0 ≤ p) (hq : q < d) :
    MonotoneOn (inwardGain R d) (Set.Icc p q) := by
  have hc : ContinuousOn (inwardGain R d) (Set.Icc p q) := fun _ hu =>
    (tip_continuous (hd.trans_le hdr) (hu.2.trans_lt hq).ne').continuousWithinAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc p q) hc
  · rw [interior_Icc]
    intro u hu
    exact (tip_derivative hd hdr ⟨hp.trans_lt hu.1,by linarith [hu.2]⟩
      (hu.2.trans hq).ne').differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro u hu
  have h := hu.2.trans hq
  rw [(tip_derivative hd hdr ⟨hp.trans_lt hu.1,by linarith⟩ h.ne').deriv]
  exact div_nonneg_of_nonpos (neg_nonpos.mpr (sqrt_nonneg _))
    (mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (sub_nonpos.mpr h.le))

theorem tip_mono_right (hd : 0 < d) (hdr : d ≤ R) (hp : d < p) (hq : q ≤ 2*R) :
    AntitoneOn (inwardGain R d) (Set.Icc p q) := by
  have hc : ContinuousOn (inwardGain R d) (Set.Icc p q) := fun _ hu =>
    (tip_continuous (hd.trans_le hdr) (hp.trans_le hu.1).ne).continuousWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Icc p q) hc
  · rw [interior_Icc]
    intro u hu
    exact (tip_derivative hd hdr ⟨(hd.trans hp).trans hu.1,hu.2.trans_le hq⟩
      (hp.trans hu.1).ne).differentiableAt.differentiableWithinAt
  rw [interior_Icc]
  intro u hu
  have h := hp.trans hu.1
  rw [(tip_derivative hd hdr ⟨hd.trans h,hu.2.trans_le hq⟩ h.ne).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sqrt_nonneg _))
    (mul_nonneg (sqrt_nonneg _) (sub_nonneg.mpr h.le))

theorem off_diag_upper (hd : 0 < d) (hdr : d ≤ R) (_hu : 0 ≤ u) :
    inwardGain R d u ≤ √d*√(2*R-d)*(√u*√(2*R-u))/(R*|d-u|) := by
  have hr := hd.trans_le hdr
  rw [tip_formula hd.le hdr]
  exact (self_le_sinh_iff.mpr (arsinh_nonneg_iff.mpr (by positivity))).trans_eq (sinh_arsinh _)

end Mimics.Endpoint
