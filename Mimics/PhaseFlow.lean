module

public import Mimics.PhaseMix
public import Mimics.StationaryPhase

@[expose] public section
noncomputable section
open Finset Mimics.Cycle Mimics.Scalar Real
open scoped Matrix ComplexConjugate
namespace Mimics.Quad
open MeasureTheory Filter Topology
open scoped ENNReal
variable {M L t s H : ℕ} {a B c : ℝ}
variable {w : (Fin L → Fin M) → ℝ}

open Work2.Model Work2.Model.Config Sampling
variable {r : ℕ} {N : Counts}
variable {ha : 0 < a} {Q : Measure Counts} {η : Measure ℝ}
variable [IsProbabilityMeasure Q] {D : Set Config}

theorem period_average {f : ℝ → ℝ} (hf : Function.Periodic f 1) (t : ℝ) :
    (∫ x, f (x+t) ∂uniform) = ∫ x, f x ∂uniform := by
  unfold uniform
  rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc (f:=f),
    ←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right,zero_add,add_comm 1,hf.intervalIntegral_add_eq t 0,zero_add]

def fieldProb (ha : 0 < a) (Q : Measure Counts) (D : Set Config) (θ : ℝ) :=
  Q.real ((grid ha θ) ⁻¹' D)

theorem field_meas (ha : 0 < a) (hd : MeasurableSet D) :
    Measurable (fieldProb ha Q D) :=
  (measurable_measure_prodMk_left (ν:=Q) (grid_measurable ha hd)).ennreal_toReal

theorem field_average (ha : 0 < a) (hd : MeasurableSet D) :
    (physical ha (uniform.prod Q)).real D = ∫ θ, fieldProb ha Q D θ ∂uniform := by
  rw [measureReal_def,physical,Measure.map_apply (grid_measurable ha) hd,
    Measure.prod_apply (grid_measurable ha hd)]
  exact (integral_toReal (measurable_measure_prodMk_left (ν:=Q)
    (grid_measurable ha hd)).aemeasurable (ae_of_all _ fun _ => measure_lt_top _ _)).symm

omit [IsProbabilityMeasure Q] in
theorem field_period (ha : 0 < a) (hs : ∀ k, Q.map (shift k) = Q) (hd : MeasurableSet D) :
    Function.Periodic (fieldProb ha Q D) 1 := by
  intro θ
  have hx : grid ha (θ+1) = grid ha θ ∘ shift (-1) := by
    funext N
    rw [Function.comp_apply,grid_shift]
    change _ = (grid ha θ N).translate _
    rw [translate_grid]
    simp [ha.ne']
  have hm : Measurable (shift (-1)) := Measurable.of_eval fun j => measurable_pi_apply (j+(-1))
  unfold fieldProb
  rw [hx,measureReal_def,measureReal_def,Set.preimage_comp,
    ←Measure.map_apply hm ((embedding_grid ha θ).measurable hd),hs]

theorem field_invariant (ha : 0 < a) (hs : ∀ k, Q.map (shift k) = Q) :
    Invariant (physical ha (uniform.prod Q)) := by
  let _ := Alignment.uniform_phase.1
  let X := physical ha (uniform.prod Q)
  let _ : IsProbabilityMeasure X :=
    (Measure.isProbabilityMeasure_map_iff (grid_measurable ha).aemeasurable).mpr inferInstance
  intro t
  change X.map (move t) = X.map id
  rw [Measure.map_id]
  apply Measure.ext
  intro D hd
  rw [Measure.map_apply (move t).measurable hd]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change X.real _ = X.real _
  unfold X
  rw [field_average ha ((move t).measurable hd),field_average ha hd,
    ←period_average (field_period ha hs hd) (t/a)]
  apply integral_congr_ae
  refine ae_of_all _ fun θ => ?_
  unfold fieldProb
  apply congrArg Q.real
  ext N
  change (grid ha θ N).translate t ∈ D ↔ _
  rw [translate_grid]
  rfl

end Mimics.Quad
