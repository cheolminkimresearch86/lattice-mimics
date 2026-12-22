module

public import Mimics.Frequency
public import Work2.Cardinal
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Wide
set_option maxHeartbeats 800000

open Work2 Sampling SchwartzMap
open scoped FourierTransform ContDiff

/- The compact-frequency differentiation argument follows Kim W17,
   CardinalSynthesis. A single edge suffices for the strict band here. -/
theorem temperate_sine :
    Function.HasTemperateGrowth (fun x : ℝ => (sineKernel x : ℂ)) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := -ContinuousLinearMap.mul ℝ ℝ
  let f := fun _ : ℝ => (1:ℂ)
  have he : (fun x : ℝ => (sineKernel x : ℂ)) =
      VectorFourier.fourierIntegral 𝐞 bandMeasure L.toLinearMap₁₂ f := by
    funext x
    rw [←box_modulation]
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    change modulation u x = 𝐞 (-(L u x)) • f u
    rw [Circle.smul_def, Real.fourierChar_apply]
    simp only [f,modulation,L,neg_apply,
      ContinuousLinearMap.mul_apply',neg_neg]
    rw [smul_eq_mul,mul_one,mul_assoc _ u x]
  rw [he]
  have hm (k : ℕ) : Integrable (fun u => ‖u‖^k * ‖f u‖) bandMeasure := by
    refine (integrable_const (μ:=bandMeasure) ((1/2:ℝ)^k)).mono'
      (by unfold f; fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp only [f,norm_one,mul_one,Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg u) k)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hu.1.le,hu.2⟩) _
  have hfm : AEStronglyMeasurable f bandMeasure := aestronglyMeasurable_const
  refine ⟨VectorFourier.contDiff_fourierIntegral L (fun i _ => hm i), ?_⟩
  intro k
  let p := fun v => VectorFourier.fourierPowSMulRight L f v k
  refine ⟨0, (∫ v, ‖p v‖ ∂bandMeasure), fun x => ?_⟩
  rw [VectorFourier.iteratedFDeriv_fourierIntegral (N := (⊤ : ℕ∞)) L
    (fun i _ => hm i) hfm (le_top : (k : ℕ∞) ≤ ⊤), pow_zero, mul_one]
  exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ p x

def edge (d : ℝ) (x : Coordinates 2) : ℂ := sineKernel (d * (x 0 - x 1))

theorem edge_growth (d : ℝ) : Function.HasTemperateGrowth (edge d) := by
  let A : Coordinates 2 →L[ℝ] ℝ := d • ((ContinuousLinearMap.proj 0 : Coordinates 2 →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj 1 : Coordinates 2 →L[ℝ] ℝ))
  exact temperate_sine.comp A.hasTemperateGrowth

def diagonal (d : ℝ) (F : SchwartzMap (Coordinates 2) ℂ) :=
  smulLeftCLM ℂ (edge d) F

theorem diagonal_apply (d : ℝ) (F : SchwartzMap (Coordinates 2) ℂ) (x : Coordinates 2) :
    diagonal d F x = F x * (sineKernel (d * (x 0 - x 1)) : ℂ) := by
  rw [diagonal,smulLeftCLM_apply (edge_growth d)]
  exact mul_comm _ _

theorem diagonal_box {b B d : ℝ} (hd : 0 ≤ d) (hw : b + d/2 < B)
    {F : SchwartzMap (Coordinates 2) ℂ} (hf : Box b F) : Box B (diagonal d F) := by
  let S : Set (Coordinates 2) := Set.univ.pi fun _ => Set.Icc (-(b+d/2)) (b+d/2)
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have he : ⇑(diagonal d F) = Sampling.attach d 0 1 F := funext (diagonal_apply d F)
  have hh : tsupport (Work2.Model.fourier (diagonal d F)) ⊆ S := by
    apply closure_minimal _ hS.isClosed
    intro ξ hξ i _
    apply abs_le.mp
    by_contra! hg
    apply hξ
    rw [he,attach_fourier F.continuous F.integrable]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hh
    have hu := hf.2 _ hh i
    rw [Pi.sub_apply] at hu
    have hq : charge d i 0 1 = d/2 := by fin_cases i <;> simp [charge]
    have hx := delta_bound hd ht 0 1 i
    rw [hq] at hx
    linarith [abs_sub_abs_le_abs_sub (ξ i) (delta d t 0 1 i)]
  exact ⟨hS.of_isClosed_subset (isClosed_tsupport _) hh,fun _ h i =>
    (abs_le.mpr (hh h i (Set.mem_univ _))).trans_lt hw⟩

end Mimics.Wide
