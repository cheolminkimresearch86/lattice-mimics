module

public import Mimics.SweepFubini
public import Mimics.LocalLog

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Filter Topology
open scoped ENNReal
variable {R x y z t u a b s : ℝ}

variable {h f : ℝ → ℝ} {A δ : ℝ}

def greenPart (R x y : ℝ) := if |x| < R then gain R x y else 0

def potential (R : ℝ) (h : ℝ → ℝ) (x : ℝ) :=
  (∫ z, correction R h z * log |x-z| ∂outerVol R) - ∫ y, h y * log |x-y| ∂innerVol R

theorem green_part_int (R x : ℝ) : Integrable (greenPart R x) (innerVol R) := by
  unfold greenPart
  by_cases hx : |x| < R
  · simp only [hx,↓reduceIte]
    exact (integrableOn_Ioc_iff_integrableOn_Ioo).mp (constant_surplus hx).1.1
  · simp only [hx,↓reduceIte]
    exact integrable_const _

theorem kernel_product (hx : |x| ≠ R) :
    Integrable (fun p => kernel R p * log |x-p.2|) ((innerVol R).prod (outerVol R)) := by
  have hm : AEStronglyMeasurable (fun p => kernel R p * log |x-p.2|)
      ((innerVol R).prod (outerVol R)) := by
    apply Measurable.aestronglyMeasurable
    unfold kernel omegaD;fun_prop
  have h0 : ∀ᵐ y ∂innerVol R, x ≠ y := by
    filter_upwards [(innerVol R).ae_ne x] with y h
    exact h.symm
  rw [integrable_prod_iff hm]
  constructor
  · filter_upwards [inside_ae R,h0] with y hy hn
    exact (kernel_log hy hx hn).1
  · let δ := abs (|x|-R)/2
    have hδ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hx))
    have hi : Integrable (fun y => log |x-y|) (innerVol R) := log_loc _ _ _
    have hu := (hi.add (green_part_int R x)).add (integrable_const (cost R x δ))
    apply hu.mono' (hm.norm.integral_prod_right')
    filter_upwards [inside_ae R,h0] with y hy hn
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact row_cost hy hx hn hδ (by unfold δ;linarith)

theorem potential_int (hb : BddData R A h) (hx : |x| ≠ R) :
    Integrable (fun z => correction R h z * log |x-z|) (outerVol R) ∧
    Integrable (fun y => h y * log |x-y|) (innerVol R) ∧
    Integrable (fun y => h y * greenPart R x y) (innerVol R) := by
  have hl : Integrable (fun y => log |x-y|) (innerVol R) := log_loc _ _ _
  have hn : ∀ᵐ y ∂innerVol R, ‖h y‖ ≤ A := by simpa only [Real.norm_eq_abs] using hb.2
  exact ⟨(sweep_swap (f:=fun z => log |x-z|) hb (kernel_product hx)).1,
    hl.bdd_mul hb.1 hn,(green_part_int R x).bdd_mul hb.1 hn⟩

theorem potential_eq (hb : BddData R A h) (hx : |x| ≠ R) :
    potential R h x = ∫ y, h y * greenPart R x y ∂innerVol R := by
  have hi := (potential_int hb hx).2
  rw [potential,(sweep_swap (f:=fun z => log |x-z|) hb (kernel_product hx)).2,
    sub_eq_iff_eq_add,add_comm,←integral_add hi.1 hi.2]
  apply integral_congr_ae
  filter_upwards [inside_ae R,(innerVol R).ae_ne x] with y hy hn
  rw [(kernel_log hy hx hn.symm).2, mul_add,greenPart]

theorem outside_zero (hb : BddData R A h) (hx : R < |x|) : potential R h x = 0 := by
  simp only [potential_eq hb hx.ne',greenPart,not_lt.mpr hx.le,↓reduceIte,mul_zero,integral_zero]

theorem interior_gain (hb : BddData R A h) (hx : |x| < R) :
    Integrable (fun y => h y * gain R x y) (innerVol R) ∧
      potential R h x = ∫ y, h y * gain R x y ∂innerVol R := by
  simpa only [greenPart,hx,↓reduceIte] using
    And.intro (potential_int hb hx.ne).2.2 (potential_eq hb hx.ne)

end Mimics.Endpoint
