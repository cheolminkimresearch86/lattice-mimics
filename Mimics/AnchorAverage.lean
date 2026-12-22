module

public import Mimics.AnchorPulse
public import Mimics.Sample

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

open Sampling
variable {r : ℕ} (F : SchwartzMap (Coordinates r) ℂ)

def slide (y : ℝ) (x : Coordinates r) := (pulse y:ℂ) * F ((fun _ => y)+x)
def cost (y : ℝ) := decayCost F * ((1+‖y‖)^(2*r) * |pulse y|)
def smoothed (x : Coordinates r) := ∫ y, slide F y x

theorem slide_cont : Continuous (Function.uncurry (slide F)) := by
  exact (Complex.continuous_ofReal.comp (pulse_cont.comp continuous_fst)).mul
    (F.continuous.comp (by fun_prop : Continuous (fun z : ℝ × Coordinates r => (fun _ => z.1)+z.2)))

theorem cost_int : Integrable (cost F) := (weighted_int _).const_mul _

theorem cost_nn (y : ℝ) : 0 ≤ cost F y := mul_nonneg (decayCost_nn _) (by positivity)

theorem slide_bound (y : ℝ) (x : Coordinates r) : ‖slide F y x‖ ≤ cost F y * radial x := by
  rw [slide,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have hy : ‖(fun _ : Fin r => y)‖ ≤ ‖y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => le_rfl)
  refine (mul_le_mul_of_nonneg_left ((radial_bound F _).trans (mul_le_mul_of_nonneg_left
    (radial_translate _ x hy) (decayCost_nn F))) (abs_nonneg _)).trans ?_
  unfold cost
  exact le_of_eq (by ring)

theorem slide_int (x : Coordinates r) : Integrable (fun y => slide F y x) :=
  ((cost_int F).mul_const (radial x)).mono'
    ((slide_cont F).comp (continuous_id.prodMk (continuous_const (y:=x)))).aestronglyMeasurable
    (ae_of_all _ fun y => slide_bound F y x)

theorem smoothed_cont : Continuous (smoothed F) := by
  refine continuous_of_dominated (F:=fun x y => slide F y x)
    (fun x => (slide_int F x).aestronglyMeasurable) ?_
    (pulse_int.norm.mul_const (SchwartzMap.seminorm ℝ 0 0 F)) ?_
  · intro x
    filter_upwards with y
    rw [slide,norm_mul,Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (F.norm_le_seminorm ℝ _) (norm_nonneg _)
  · exact ae_of_all _ fun y => (slide_cont F).comp ((continuous_const (y:=y)).prodMk continuous_id)

theorem smoothed_bound (x : Coordinates r) : ‖smoothed F x‖ ≤ (∫ y, cost F y) * radial x := by
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_mul_const]
  exact integral_mono (slide_int F x).norm ((cost_int F).mul_const _) (fun y => slide_bound F y x)

theorem smoothed_int (hr : 0 < r) : Integrable (smoothed F) :=
  ((radial_integrable hr).const_mul _).mono' (smoothed_cont F).aestronglyMeasurable
    (ae_of_all _ (smoothed_bound F))

end Mimics.Coupling
