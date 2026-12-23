module

public import Revision.DLaw
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling.Derivative
set_option maxHeartbeats 800000

variable {a : ℝ} {P : Measure Counts} {c : Coeff} {D : Set Counts}

def bothCost (c : Coeff) (j : ℤ) := termCost c j + termCost c (j+1)

theorem both_sum (c : Coeff) : Summable (bothCost c) :=
  (cost_summable c).add ((cost_summable c).comp_injective (Equiv.addRight (1:ℤ)).injective)

theorem closed_bound (c : Coeff) {θ : ℝ} (ht : θ ∈ Set.Icc (0:ℝ) 1) (j : ℤ) (N : Counts) :
    ‖termScore c j θ N‖ ≤ bothCost c j := by
  rcases lt_or_eq_of_le ht.2 with h|h
  · exact (termScore_bound c ⟨ht.1,h⟩ j N).trans (le_add_of_nonneg_right (termCost_nn _ _))
  subst θ
  refine le_add_of_nonneg_of_le (termCost_nn _ _) ?_
  rw [termScore,Real.norm_eq_abs,abs_mul,show 1+(j:ℝ) = 0+((j+1:ℤ):ℝ) by push_cast;ring]
  exact mul_le_mul (pulse_major ⟨le_rfl,zero_lt_one⟩ (j+1)) (base_bound c _) (abs_nonneg _)
    (mul_nonneg scale_nn (Tail.weight_nn _))

theorem closed_slice (P : Measure Counts) [IsProbabilityMeasure P] (c : Coeff) (D : Set Counts) :
    ContinuousOn (slice c P D) (Set.Icc (0:ℝ) 1) := by
  have ht (N : Counts) : ContinuousOn (fun θ => score c θ N) (Set.Icc (0:ℝ) 1) :=
    continuousOn_tsum (f:=fun j θ => termScore c j θ N)
      (fun j => ((pulse_cont.comp (continuous_id.add_const (j:ℝ))).mul continuous_const).continuousOn)
      (both_sum c) (fun j _ h => closed_bound c h j N)
  refine continuousOn_of_dominated (F:=fun θ N => density c (θ,N))
    (fun θ _ => ((density_meas c).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    ?_ (integrable_const (1+‖epsilon c‖*(∑' j, bothCost c j))) ?_
  · intro θ h
    filter_upwards with N
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => closed_bound c h j N) (both_sum c)
    unfold density jointScore score
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hs).trans
      (hs.tsum_le_tsum (fun j => closed_bound c h j N) (both_sum c))) (norm_nonneg _))
  · exact ae_of_all _ fun N => continuousOn_const.add ((ht N).const_mul (epsilon c))

theorem at_right (c : Coeff) (N : Counts) : score c 1 N = score c 0 (shift (-1) N) := by
  unfold score
  rw [← (Equiv.addRight (1:ℤ)).tsum_eq (fun j => termScore c j 0 (shift (-1) N))]
  apply tsum_congr
  intro j
  have he : shift (j+1) (shift (-1) N) = shift j N := by
    funext i; unfold shift; congr 1;omega
  change termScore c j 1 N = termScore c (j+1) 0 (shift (-1) N)
  rw [termScore,termScore,he,zero_add,Int.cast_add,Int.cast_one,add_comm (j:ℝ)]

theorem shifted_slice (hp : Sampled a P) (c : Coeff) (hd : MeasurableSet D) :
    slice c P (back D) 1 = slice c P D 0 := by
  rw [slice,slice,←integral_indicator (back_meas hd),←integral_indicator hd,
    ←reindex hp (-1) (D.indicator (fun N => density c (0,N)))]
  apply integral_congr_ae
  filter_upwards with N
  have he : density c (1,N) = density c (0,shift (-1) N) := by
    rw [density,jointScore,at_right]
    rfl
  by_cases h : shift (-1) N ∈ D
  · rw [Set.indicator_of_mem (show N ∈ back D from h),Set.indicator_of_mem h,he]
  · rw [Set.indicator_of_notMem (show N ∉ back D from h),Set.indicator_of_notMem h]

theorem product_slice [IsProbabilityMeasure P] {Q : Measure Counts} [IsProbabilityMeasure Q]
    (hq : tilt c P = uniform.prod Q) (hd : MeasurableSet D) :
    Set.EqOn (slice c P D) (fun _ => Q.real D) (Set.Icc (0:ℝ) 1) := by
  let _ := Alignment.uniform_phase.1
  have hi : Integrable (slice c P D) uniform := by
    rw [uniform,restrict_Ico_eq_restrict_Icc]
    exact (closed_slice P c D).integrableOn_Icc
  have he : slice c P D =ᵐ[uniform] fun _ => Q.real D := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hi (integrable_const _)
    intro I hI _
    rw [←rect_real c P hI hd,hq,setIntegral_const,smul_eq_mul,Measure.real,Measure.prod_prod,
      ENNReal.toReal_mul]
    rfl
  rw [uniform,restrict_Ico_eq_restrict_Icc] at he
  apply Measure.eqOn_of_ae_eq he (closed_slice P c D) continuousOn_const
  rw [interior_Icc,closure_Ioo zero_ne_one]


end Mimics.Coupling.Derivative
