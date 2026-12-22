module

public import Mimics.KernelMonotone
public import Mimics.TwoMonotone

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

def farWeight (R d u : ℝ) := √u * inwardGain R d u

theorem far_slope (hd : 0 < d) (hdr : d ≤ R) (hu : d < u) (ht : u < 2*R) :
    HasDerivAt (farWeight R d)
      (1/(2*√u)*inwardGain R d u +
        √u*(-√(d*(2*R-d))/(√(u*(2*R-u))*(u-d)))) u :=
  ((hasDerivAt_id' u).sqrt (hd.trans hu).ne').mul
    (tip_derivative hd hdr ⟨hd.trans hu,ht⟩ hu.ne)

theorem far_falls (hd : 0 < d) (hdr : d ≤ R) (hu : d < u) (ht : u < 2*R) :
    deriv (farWeight R d) u ≤ 0 := by
  have hr := hd.trans_le hdr
  have hp := hd.trans hu
  have h1 := sub_pos.mpr hu
  have h2 := sub_pos.mpr ht
  have hh := off_diag_upper hd hdr hp.le
  rw [abs_sub_comm,abs_of_pos h1] at hh
  rw [(far_slope hd hdr hu ht).deriv,sqrt_mul hd.le,sqrt_mul hp.le]
  apply (add_le_add_left (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 1/(2*√u))) _).trans
  field_simp
  rw [sq_sqrt h2.le]
  nlinarith [mul_nonneg hp.le (show 0 ≤ √d*√(2*R-d) by positivity)]

theorem far_anti (hd : 0 < d) (hdr : d ≤ R) :
    AntitoneOn (farWeight R d) (Set.Icc (2*d) (2*R)) := by
  have hc : ContinuousOn (farWeight R d) (Set.Icc (2*d) (2*R)) := by
    intro u hu
    exact (continuous_sqrt.continuousAt.mul
      (tip_continuous (hd.trans_le hdr) (by linarith [hu.1] : d ≠ u))).continuousWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
  · rw [interior_Icc];intro u hu
    exact (far_slope hd hdr (by linarith [hu.1] : d < u) hu.2).differentiableAt.differentiableWithinAt
  rw [interior_Icc];intro u hu
  exact far_falls hd hdr (by linarith [hu.1]) hu.2

theorem rad_pair (hr : 0 < R) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    √(2*R-d)*√(2*R-u) ≤ 2*R := by
  apply (mul_le_mul (sqrt_le_sqrt (sub_le_self (2*R) hd))
    (sqrt_le_sqrt (sub_le_self (2*R) hu)) (sqrt_nonneg _) (sqrt_nonneg _)).trans
  rw [mul_self_sqrt (by positivity)]

theorem far_cap (hd : 0 < d) (hdr : d ≤ R) : farWeight R d (2*d) ≤ 4*√d := by
  have hr := hd.trans_le hdr
  have hh := off_diag_upper hd hdr (by positivity : 0 ≤ 2*d)
  rw [show d-2*d= -d by ring,abs_neg,abs_of_pos hd] at hh
  apply (mul_le_mul_of_nonneg_left hh (sqrt_nonneg _)).trans
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (rad_pair hr hd.le (show 0 ≤ 2*d by positivity))
    (show 0 ≤ (2*d)*√d by positivity)
  rw [show √(2*d)*(√d*√(2*R-d)*(√(2*d)*√(2*R-2*d))) =
    (√(2*d))^2 * √d * (√(2*R-d)*√(2*R-2*d)) by ring,sq_sqrt (by positivity)]
  linarith only [he]

end Mimics.Endpoint
