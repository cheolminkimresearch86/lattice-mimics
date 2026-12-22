module

public import Mimics.PhaseFlow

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

def FlowEvent (ha : 0 < a) (Q : Measure Counts) (D : Set Config) :=
  ∀ t : ℝ, (move t) ⁻¹' D =ᵐ[physical ha (uniform.prod Q)] D

theorem field_sections (he : FlowEvent ha Q D) (t : ℝ) :
    ∀ᵐ θ ∂uniform, (grid ha θ) ⁻¹' ((move t) ⁻¹' D) =ᵐ[Q] (grid ha θ) ⁻¹' D := by
  let _ := Alignment.uniform_phase.1
  exact Measure.ae_ae_of_ae_prod (ae_of_ae_map (grid_measurable ha).aemeasurable (he t))

theorem field_binary (hq : ShiftErgodic Q) (hd : MeasurableSet D) (he : FlowEvent ha Q D) :
    ∀ᵐ θ ∂uniform, Q (grid ha θ ⁻¹' D) = 0 ∨ Q (grid ha θ ⁻¹' D) = 1 := by
  filter_upwards [ae_all_iff.mpr (fun k : ℤ => field_sections he (-a*k))] with θ hθ
  refine hq.2 _ ((embedding_grid ha θ).measurable hd) (fun k => ?_)
  filter_upwards [hθ k] with N hN
  change grid ha θ (shift k N) ∈ D ↔ grid ha θ N ∈ D
  rw [grid_shift]
  exact hN

theorem field_const (hq : ShiftErgodic Q) (hd : MeasurableSet D) (he : FlowEvent ha Q D) :
    ∀ᵐ θ ∂uniform, fieldProb ha Q D θ = (physical ha (uniform.prod Q)).real D := by
  let _ := Alignment.uniform_phase.1
  let f := fieldProb ha Q D
  have hm : Measurable f := field_meas ha hd
  have hα : ∀ᵐ θ ∂uniform, ∀ᵐ u ∂uniform, f (θ+u) = f θ := by
    apply (Measure.ae_ae_comm (p:=fun θ u : ℝ => f (θ+u) = f θ)
      (measurableSet_eq_fun (hm.comp (measurable_fst.add measurable_snd))
        (hm.comp measurable_fst))).mpr
    refine ae_of_all _ fun u => ?_
    filter_upwards [field_sections he (a*u)] with θ hθ
    apply measureReal_congr
    filter_upwards [hθ] with N hN
    change (grid ha θ N).translate (a*u) ∈ D ↔ grid ha θ N ∈ D at hN
    rw [translate_grid,mul_div_cancel_left₀ _ ha.ne'] at hN
    exact hN
  filter_upwards [hα] with θ hθ
  rw [field_average ha hd,←period_average (field_period ha hq.1 hd) θ]
  change f θ = ∫ u, f (u+θ) ∂uniform
  calc
    _ = ∫ _ : ℝ, f θ ∂uniform := by simp
    _ = _ := integral_congr_ae (hθ.mono fun u hu => by rw [add_comm]; exact hu.symm)

theorem flow_ergodic (ha : 0 < a) (hq : ShiftErgodic Q) :
    FlowErgodic (physical ha (uniform.prod Q)) := by
  let _ := Alignment.uniform_phase.1
  let _ : IsProbabilityMeasure (physical ha (uniform.prod Q)) :=
    (Measure.isProbabilityMeasure_map_iff (grid_measurable ha).aemeasurable).mpr inferInstance
  refine ⟨field_invariant ha hq.1,fun D hd he => ?_⟩
  have he' : FlowEvent ha Q D := he
  obtain ⟨θ,hb,ht⟩ := ((field_binary hq hd he').and (field_const hq hd he')).exists
  have hu : Q (grid ha θ ⁻¹' D) = physical ha (uniform.prod Q) D :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ht
  rwa [←hu]

end Mimics.Quad
