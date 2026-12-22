module

public import Mimics.PhaseRate
public import Mimics.PhaseMix
public import Mimics.GapMass

@[expose] public section
noncomputable section
open Finset Real
namespace Mimics.Endpoint
set_option maxHeartbeats 800000

open MeasureTheory Work2.Model Filter Topology
open scoped ENNReal
variable {a B θ : ℝ} {ha : 0 < a} {P Q : Measure Counts} {ν : Measure ℝ} {J : Measure Joint}

open Gaps Work2.Model.Config

theorem sample_mean (hp : Sampled a P) : (∫ N, (N 0 : ℝ) ∂P) = a := by
  have he : (fun N : Counts => (N 0 : ℝ)) =ᵐ[P] (run 0).indicator (fun _ => (1:ℝ)) := by
    filter_upwards [hp.2.1] with N hN
    have h : N ∈ run 0 ↔ N 0 = 1 := by
      simp only [run,Set.mem_ofPred_eq,vac,Nat.cast_zero]
      exact ⟨And.right,fun e => ⟨fun _ hj hk => (not_lt_of_ge hj hk).elim,e⟩⟩
    by_cases hx : N 0 = 1
    · simp [Set.indicator_of_mem (h.mpr hx),hx]
    · rw [Set.indicator_of_notMem (h.not.mpr hx),show N 0 = 0 from by have := hN 0;omega]
      exact Nat.cast_zero
  rw [integral_congr_ae he,integral_indicator_const _ (run_meas _),smul_eq_mul,mul_one]
  exact b_zero hp

def cellEvent (a : ℝ) (E : Set ℝ) := cell a 0 ∩ ((fun x => x/a) ⁻¹' E)

theorem read_phase (ha : 0 < a) (hp : Sampled a P) (hv : Phase ν)
    {E : Set ℝ} (he : MeasurableSet E) :
    (physical ha (ν.prod P)).bind countingMeasure (cellEvent a E) = ν E * ENNReal.ofReal a := by
  let _ := hv.1
  let _ := hp.1
  have hs : MeasurableSet (cellEvent a E) :=
    measurableSet_Ico.inter (he.preimage (by fun_prop))
  rw [Measure.bind_apply hs measurable_countingMeasure.aemeasurable,physical,
    lintegral_map (show Measurable (fun C : Config => C.countingMeasure (cellEvent a E)) from
      (Measure.measurable_coe hs).comp measurable_countingMeasure) (grid_measurable ha)]
  have heq : (fun p : Joint => (grid ha p.1 p.2).countingMeasure (cellEvent a E)) =ᵐ[ν.prod P]
      (fun p => E.indicator (fun _ => (p.2 0 : ℝ≥0∞)) p.1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hv.2] with p h
    simp only [countingMeasure_apply _ hs,grid_count]
    rw [tsum_eq_single 0]
    · have hm : site a p.1 0 ∈ cellEvent a E ↔ p.1 ∈ E := by
        rw [cellEvent,Set.mem_inter_iff,site_mem_cell_iff ha h,Set.mem_preimage]
        simp [site,mul_div_cancel_left₀ _ ha.ne']
      by_cases t : p.1 ∈ E
      · rw [Set.indicator_of_mem t,Set.indicator_of_mem (hm.mpr t)]
      · rw [Set.indicator_of_notMem t,Set.indicator_of_notMem (hm.not.mpr t)]
    · intro j hj
      exact Set.indicator_of_notMem (fun hj' : site a p.1 j ∈ cellEvent a E => hj ((site_mem_cell_iff ha h _ _).mp hj'.1)) _
  rw [lintegral_congr_ae heq,lintegral_prod]
  · have h0 := Quad.slot_integral (Binary.reference_stationary hp)
      (hp.2.1.mono fun _ h j => (h j).trans (by decide)) (fun k => k) 0
    rw [sample_mean hp] at h0
    calc
      _ = ∫⁻ x, E.indicator (fun _ => ENNReal.ofReal a) x ∂ν := by
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ E
        · simpa only [Set.indicator_of_mem hx] using h0
        · simp [Set.indicator_of_notMem hx]
      _ = _ := by rw [lintegral_indicator he,setLIntegral_const,mul_comm]
  · have hm : Measurable (fun p : Joint => (p.2 0:ℝ≥0∞)) :=
      (measurable_of_countable _).comp ((measurable_pi_apply _).comp measurable_snd)
    exact (hm.indicator (he.preimage measurable_fst)).aemeasurable

theorem phase_options (ha : 0 < a) (hB : 0 < B) (hw : a*(1+B) ≤ 1)
    (hp : Sampled a P) (hv : Phase ν) :
    Mimic B (physical ha (ν.prod P)) ∧ (IntensityOne (physical ha (ν.prod P)) ↔ ν = uniform) := by
  let _ := hp.1
  have hb := hp.2.1.mono fun _ h j => (h j).trans (show 1 ≤ 2 by decide)
  have hi := Quad.intensity ha (Binary.reference_stationary hp) hb (sample_mean hp)
  refine ⟨Quad.independent_mimic hB hb (sampled_mimic hp ha hw) hv,?_,fun e => e.symm ▸ hi⟩
  intro ht
  apply Measure.ext
  intro E he
  have h := read_phase ha hp hv he
  have hu := read_phase ha hp Alignment.uniform_phase he
  unfold IntensityOne at ht hi
  rw [ht] at h
  rw [hi] at hu
  exact (ENNReal.mul_left_inj (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top).mp
    (h.symm.trans hu)

end Mimics.Endpoint
