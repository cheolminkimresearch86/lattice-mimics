module

public import Mimics.PhaseCells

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

variable [IsProbabilityMeasure Q]
open Set

theorem slot_rate (ha : 0 < a) (hq : ∀ k, Q.map (shift k) = Q)
    (hc : ∀ᵐ N ∂Q, ∀ j, N j ≤ 2) (g : ℕ → ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ p, ∑' j : ℤ, s.indicator (fun _ => (g (p.2 j) : ℝ≥0∞))
      (site a p.1 j) ∂uniform.prod Q) =
        ENNReal.ofReal ((∫ N, (g (N 0) : ℝ) ∂Q) / a) * volume s := by
  let _ := Alignment.uniform_phase.1
  let f (j : ℤ) (p : Joint) := s.indicator (fun _ => (g (p.2 j) : ℝ≥0∞)) (site a p.1 j)
  let w := ENNReal.ofReal (∫ N, (g (N 0) : ℝ) ∂Q)
  have hm (j : ℤ) : Measurable (f j) := by
    simp only [f,Set.indicator]
    apply Measurable.ite
    · exact hs.preimage (by unfold site; fun_prop)
    · exact (measurable_of_countable (fun n : ℕ => (g n:ℝ≥0∞))).comp
        ((measurable_pi_apply j).comp measurable_snd)
    · exact measurable_const
  have he (j : ℤ) : (∫⁻ p, f j p ∂uniform.prod Q) =
      w * uniform ((fun θ => site a θ j) ⁻¹' s) := by
    let V := (fun θ => site a θ j) ⁻¹' s
    have hv : MeasurableSet V := hs.preimage (by unfold site;fun_prop)
    rw [lintegral_prod _ (hm j).aemeasurable]
    calc
      _ = ∫⁻ θ, V.indicator (fun _ => w) θ ∂uniform := by
        apply lintegral_congr
        intro θ
        by_cases ht : site a θ j ∈ s
        · simp only [f,Set.indicator_of_mem ht,Set.indicator_of_mem (show θ ∈ V from ht)]
          exact slot_integral hq hc g j
        · simp [f,Set.indicator_of_notMem ht,Set.indicator_of_notMem (show θ ∉ V from ht)]
      _ = _ := by rw [lintegral_indicator hv,setLIntegral_const]
  rw [lintegral_tsum (f:=f) (fun j => (hm j).aemeasurable)]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left,site_volume ha hs,←mul_assoc,div_eq_mul_inv,
    ENNReal.ofReal_mul (integral_nonneg fun _ => Nat.cast_nonneg _)]

theorem ordered (ha : 0 < a) (hq : ∀ k, Q.map (shift k) = Q)
    (hc : ∀ᵐ N ∂Q, ∀ j, N j ≤ 2) :
    OrderedRate a (uniform.prod Q) (contact Q / a) :=
  fun _ hs => slot_rate ha hq hc (fun k => k.descFactorial 2) hs

theorem intensity (ha : 0 < a) (hq : ∀ k, Q.map (shift k) = Q)
    (hc : ∀ᵐ N ∂Q, ∀ j, N j ≤ 2) (hm : (∫ N, (N 0 : ℝ) ∂Q) = a) :
    IntensityOne (physical ha (uniform.prod Q)) := by
  apply Measure.ext
  intro s hs
  rw [Measure.bind_apply hs measurable_countingMeasure.aemeasurable,physical,
    lintegral_map (show Measurable (fun C : Config => C.countingMeasure s) from
      (Measure.measurable_coe hs).comp measurable_countingMeasure) (grid_measurable ha)]
  simp only [countingMeasure_apply _ hs,grid_count]
  have he := slot_rate ha hq hc (fun k => k) hs
  rwa [hm,div_self ha.ne',ENNReal.ofReal_one,one_mul] at he

end Mimics.Quad
