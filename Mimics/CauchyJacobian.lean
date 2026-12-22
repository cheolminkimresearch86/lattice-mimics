module

public import Mimics.CauchyRays

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

def cDensity (R y s : ℝ) := coord R y / (π * (coord R y ^ 2 + s^2))
def cLaw (R y : ℝ) : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (cDensity R y s))

theorem cRadius (hr : 0 < R) (hs : s ∈ halfAxis) :
    √(cMap R s ^ 2 - R^2) = 2*R*s/|s^2-1| := by
  have h := hs.1
  have hu := hs.2
  rw [show cMap R s ^ 2 - R^2 = (2*R*s)^2/(s^2-1)^2 by
        unfold cMap;field_simp;ring, sqrt_div (sq_nonneg _),sqrt_sq (by positivity),sqrt_sq_eq_abs]

theorem cDist (hy : |y| < R) (hs : s ∈ halfAxis) :
    |cMap R s - y| = (R-y)*(coord R y ^ 2 + s^2)/|s^2-1| := by
  have h := sub_pos.mpr (abs_lt.mp hy).2
  have hu := hs.2
  rw [show cMap R s-y = (R-y)*(coord R y ^ 2 + s^2)/(s^2-1) by
    rw [cMap,coord_sq hy];field_simp;ring,abs_div, abs_of_nonneg (by positivity)]

theorem cJacobian (hy : |y| < R) (hs : s ∈ halfAxis) :
    |cSpeed R s| * omegaD R y (cMap R s) = cDensity R y s + cDensity R y s := by
  have hr := (abs_nonneg y).trans_lt hy
  have hu := abs_pos.mpr hs.2
  have hd := sub_pos.mpr (abs_lt.mp hy).2
  have hp := hs.1
  have hw := coord_pos hy
  have hk := pi_pos
  rw [omegaD,cRadius hr hs,cDist hy hs,coord_rad hy,cSpeed,abs_div,abs_neg,
    abs_of_pos (by positivity),abs_of_pos (sq_pos_of_ne_zero hs.2),←sq_abs (s^2-1), cDensity]
  field_simp
  ring

theorem even_area {f : ℝ → ℝ≥0∞} (he : ∀ s, f (-s) = f s) :
    (∫⁻ s, f s) = ∫⁻ s in halfAxis, f s + f s := by
  have hm := halfAxis_meas
  have hs : (∫⁻ s in halfAxisᶜ, f s) = ∫⁻ s in halfAxis, f s := by
    rw [← lintegral_indicator hm.compl, ←lintegral_indicator hm,←lintegral_neg_eq_self
      (halfAxisᶜ.indicator f)]
    apply lintegral_congr_ae
    filter_upwards [volume.ae_ne 0, volume.ae_ne 1, volume.ae_ne (-1)] with s h0 h1 hn
    have h : s^2-1 ≠ 0 := by
      rw [show s^2-1=(s-1)*(s+1) by ring]
      exact mul_ne_zero (sub_ne_zero.mpr h1) (by simpa [sub_neg_eq_add] using sub_ne_zero.mpr hn)
    have ha : -s ∈ halfAxisᶜ ↔ s ∈ halfAxis := by
      simp only [Set.mem_compl_iff,halfAxis,Set.mem_ofPred_eq,neg_sq]
      grind
    by_cases k : s ∈ halfAxis
    · rw [Set.indicator_of_mem (ha.mpr k),Set.indicator_of_mem k,he]
    · rw [Set.indicator_of_notMem (mt ha.mp k),Set.indicator_of_notMem k]
  rw [←lintegral_add_compl f hm,hs,←two_mul]
  simp_rw [←two_mul]
  rw [lintegral_const_mul' _ _ (by norm_num)]

end Mimics.Endpoint
