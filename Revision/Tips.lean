module
public import Revision.Seam
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set
namespace Mimics.Endpoint.Seam
set_option maxHeartbeats 1300000
variable {R A x z : ℝ} {h : ℝ → ℝ}

def tipPower := (Ioo (0:ℝ) 1).indicator (fun t : ℝ => t ^ (-(3/4):ℝ))
theorem tip_int : Integrable tipPower :=
  ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr
     (by norm_num : (-1:ℝ) < -(3/4))).integrable_indicator measurableSet_Ioo
theorem tip_nn (t : ℝ) : 0 ≤ tipPower t := by
  by_cases ht : t ∈ Ioo (0:ℝ) 1
  · rw [tipPower,indicator_of_mem ht]; exact rpow_nonneg ht.1.le _
  · rw [tipPower,indicator_of_notMem ht]
theorem tip_both (R z : ℝ) :
    tipPower (|z|-R) ≤ tipPower (z-R)+tipPower (-z-R) := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h];exact le_add_of_nonneg_right (tip_nn _)
  · rw [abs_of_nonpos h];exact le_add_of_nonneg_left (tip_nn _)

theorem tip_singularity (hr : 0 < R) (ha : 0 ≤ A) (hb : BddData R A h)
    (hx : |x| = R) (hz : R < |z|) (hs : |x-z| < 1) :
    |correction R h z| * |log (|x-z|)| ≤
      8*A*√R * (tipPower (z-R) + tipPower (-z-R)) := by
  let t := |z|-R
  have ht : 0 < t := sub_pos.mpr hz
  have hl : t ≤ |x-z| := by
    rw [abs_sub_comm];exact (show |z|-R ≤ |z-x| by rw [← hx];exact abs_sub_abs_le_abs_sub _ _)
  have hh : |log (|x-z|)| ≤ 4*(t ^ (1/4:ℝ))⁻¹ := by
    rw [abs_of_nonpos (log_nonpos (abs_nonneg _) hs.le)]
    have hw := log_le_rpow_div (inv_nonneg.mpr ht.le) (by norm_num : (0:ℝ)<1/4)
    rw [log_inv,inv_rpow ht.le] at hw
    linarith [log_le_log ht hl]
  have hu := (zeta_bound hr ha hb hz).1
  rw [zeta_out hz] at hu
  refine (mul_le_mul hu hh (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tip_both R z) (by positivity : 0 ≤ 8*A*√R))
  change 2*A*√(R/t) * (4*(t ^ (1/4:ℝ))⁻¹) ≤ 8*A*√R*tipPower t
  rw [tipPower,indicator_of_mem (show t ∈ Ioo (0:ℝ) 1 from ⟨ht,hl.trans_lt hs⟩),
    sqrt_div hr.le,sqrt_eq_rpow t,rpow_neg ht.le,
    show (3/4:ℝ) = 1/2+1/4 by norm_num,rpow_add ht]
  exact le_of_eq (by field_simp; ring)

theorem outer_tip_log (hr : 0 < R) (ha : 0 ≤ A) (hb : BddData R A h) (hx : |x| = R) :
    Integrable (fun z => correction R h z * log |x-z|) (outerVol R) := by
  have hc := (correction_mass hb).1
  have hi := (potential_int hb (show |(0:ℝ)| ≠ R by simpa using hr.ne)).1
  have ht := (tip_int.comp_sub_right R)
  have ht' : Integrable (fun z => tipPower (z-R)+tipPower (-z-R)) (outerVol R) :=
    (ht.add ht.comp_neg).restrict
  apply (((hc.abs.mul_const 1).add hi.abs).add (ht'.const_mul (8*A*√R))).mono'
    (hc.aestronglyMeasurable.mul ((show Measurable (fun z => log |x-z|) by fun_prop).aestronglyMeasurable))
  filter_upwards [ae_restrict_mem (ray_meas R)] with z hz
  change R < |z| at hz
  simp only [Real.norm_eq_abs,abs_mul,Pi.mul_apply,Pi.add_apply,zero_sub,abs_neg,mul_one]
  rcases lt_or_ge |x-z| 1 with h1|h1
  · exact le_add_of_nonneg_of_le (by positivity) (tip_singularity hr ha hb hx hz h1)
  have hu := log_le_log (zero_lt_one.trans_le h1)
    (show |x-z| ≤ 2*|z| by linarith [abs_sub x z])
  rw [log_mul (by norm_num) (hr.trans hz).ne'] at hu
  rw [abs_of_nonneg (log_nonneg h1)]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (add_nonneg (tip_nn _) (tip_nn _)))
  linarith only [mul_le_mul_of_nonneg_left
    (show log |x-z| ≤ 1 + |log (|z|)| by linarith [Cuts.log_two,le_abs_self (log |z|)])
    (abs_nonneg (correction R h z))]

theorem line_potential (hr : 0 < R) (ha : 0 ≤ A) (hb : BddData R A h) (x : ℝ) :
    Integrable (fun z => zetaD R h z * log |x-z|) ∧
    (∫ z, zetaD R h z * log |x-z|) = potential R h x := by
  by_cases hx : |x| = R
  · have h1 := IntegrableOn.integrable_indicator (outer_tip_log hr ha hb hx) (ray_meas R)
    have hl : Integrable (fun y => log |x-y|) (innerVol R) := log_loc _ _ _
    have hn : ∀ᵐ y ∂innerVol R, ‖h y‖ ≤ A := by simpa only [Real.norm_eq_abs] using hb.2
    have h2 := IntegrableOn.integrable_indicator (hl.bdd_mul hb.1 hn) measurableSet_Ioo
    have he : (fun z => zetaD R h z * log |x-z|) =
        (rays R).indicator (fun z => correction R h z * log |x-z|) -
        (Set.Ioo (-R) R).indicator (fun z => h z * log |x-z|) := by
      funext z
      simp only [Pi.sub_apply,zetaD,sub_mul,Set.indicator_mul_left]
    rw [he]
    refine ⟨h1.sub h2,?_⟩
    rw [integral_sub' h1 h2,integral_indicator (ray_meas R),integral_indicator measurableSet_Ioo]
    rfl
  · exact zeta_log hb hx
end Mimics.Endpoint.Seam
