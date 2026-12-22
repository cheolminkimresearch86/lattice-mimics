module

public import Mimics.TiltLaw
public import Mimics.PhaseRate

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

variable {a : ℝ} {J : Measure Joint} {P : Measure Counts} {c : Coeff}

def sites (a : ℝ) (J : Measure Joint) :=
  ∀ (j : ℤ) (I : Set ℝ), MeasurableSet I →
    J (I ×ˢ Binary.occupied {j}) = uniform I * ENNReal.ofReal a

def conditionalMeans (a : ℝ) (J : Measure Joint) :=
  ∀ j : ℤ, Integrable (fun p : Joint => (p.2 j : ℝ)) J ∧
    ∀ I : Set ℝ, MeasurableSet I →
      (∫ p in Prod.fst ⁻¹' I, (p.2 j:ℝ) ∂J) = uniform.real I * a

def simple (J : Measure Joint) := ∀ᵐ p ∂J, ∀ j, p.2 j ≤ 1

theorem one_site (hp : Sampled a P) (j : ℤ) : P (Binary.occupied {j}) = ENNReal.ofReal a := by
  let _ := hp.1
  have he : Binary.occupied {j} = {N : Counts | ∀ _ : Unit, N j = 1} := by
    ext N; simp [Binary.occupied]
  have h : P.real (Binary.occupied {j}) = a := by
    rw [he,mass_any hp (fun _ : Unit => j) (fun _ _ _ => Subsingleton.elim _ _), Matrix.det_unique]
    exact diag_k _ _
  rw [←h,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem original_sites (hp : Sampled a P) : sites a (uniform.prod P) := by
  let _ := hp.1
  intro j I _
  rw [Measure.prod_prod,one_site hp j]

theorem tilted_sites (hp : Sampled a P) (hc : balanced P c) : sites a (tilt c P) := by
  let _ := hp.1
  intro j I hI
  rw [neutral c P hI (Binary.occupied_meas _) (fun _ ht => score_site_zero hp hc ht j),one_site hp j]

theorem original_simple (hp : Sampled a P) : simple (uniform.prod P) := by
  let _ := Alignment.uniform_phase.1
  exact Measure.quasiMeasurePreserving_snd.ae hp.2.1

theorem tilted_simple (hp : Sampled a P) (c : Coeff) : simple (tilt c P) :=
  (tilt_ac c P).ae_le (original_simple hp)

theorem conditional (ha : 0 < a) (hj : JointLaw J) (hb : simple J) (hs : sites a J) :
    conditionalMeans a J := by
  let _ := hj.1
  let _ := Alignment.uniform_phase.1
  intro j
  have he : (fun p : Joint => (p.2 j:ℝ)) =ᵐ[J]
      (Prod.snd ⁻¹' Binary.occupied {j}).indicator (fun _ => (1:ℝ)) := by
    filter_upwards [hb] with p hp
    have h := hp j
    rcases (show p.2 j = 0 ∨ p.2 j = 1 by omega) with he|he <;>
      simp [Set.indicator,Binary.occupied,he]
  have hm : MeasurableSet (Prod.snd ⁻¹' Binary.occupied {j} : Set Joint) :=
    (Binary.occupied_meas {j}).preimage measurable_snd
  refine ⟨((integrable_const _).indicator hm).congr he.symm,fun I hI => ?_⟩
  rw [integral_congr_ae (ae_restrict_of_ae he),integral_indicator_const _ hm,
    smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply hm,
    show (Prod.snd ⁻¹' Binary.occupied {j} : Set Joint) ∩ Prod.fst ⁻¹' I =
      I ×ˢ Binary.occupied {j} by ext p; exact and_comm,
    hs j I hI,ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le]
  rfl

theorem intensity (ha : 0 < a) (hj : JointLaw J) (hb : simple J) (hs : sites a J) :
    IntensityOne (physical ha J) := by
  let _ := hj.1
  apply Measure.ext
  intro E hE
  rw [Measure.bind_apply hE Config.measurable_countingMeasure.aemeasurable,physical,
    lintegral_map (show Measurable (fun C : Config => C.countingMeasure E) from
      (Measure.measurable_coe hE).comp Config.measurable_countingMeasure) (grid_measurable ha)]
  simp only [Config.countingMeasure_apply _ hE,grid_count]
  let W (j : ℤ) := (fun θ => site a θ j) ⁻¹' E
  let D (j : ℤ) := W j ×ˢ Binary.occupied {j}
  have hw (j : ℤ) : MeasurableSet (W j) := hE.preimage (by unfold site;fun_prop)
  have hd (j : ℤ) : MeasurableSet (D j) := (hw j).prod (Binary.occupied_meas _)
  let f (j : ℤ) := (D j).indicator (fun _ => (1:ℝ≥0∞))
  have he : (fun p : Joint => ∑' j : ℤ, E.indicator (fun _ => (p.2 j:ℝ≥0∞)) (site a p.1 j))
      =ᵐ[J] fun p => ∑' j, f j p := by
    filter_upwards [hb] with p hp
    apply tsum_congr
    intro j
    have h := hp j
    have hx : p ∈ D j ↔ site a p.1 j ∈ E ∧ p.2 j = 1 := by
      change site a p.1 j ∈ E ∧ p.2 ∈ Binary.occupied {j} ↔ _
      simp [Binary.occupied]
    unfold f
    by_cases h1 : p ∈ D j
    · rw [Set.indicator_of_mem (hx.mp h1).1,Set.indicator_of_mem h1,(hx.mp h1).2,Nat.cast_one]
    · rw [Set.indicator_of_notMem h1]
      by_cases h2 : site a p.1 j ∈ E
      · have hn : p.2 j ≠ 1 := fun e => h1 (hx.mpr ⟨h2,e⟩)
        rw [Set.indicator_of_mem h2,show p.2 j = 0 by omega,Nat.cast_zero]
      · rw [Set.indicator_of_notMem h2]
  rw [lintegral_congr_ae he,lintegral_tsum (f:=f) (fun j =>
    (measurable_const.indicator (hd j)).aemeasurable)]
  have hh (j) : (∫⁻ p, f j p ∂J) = uniform (W j) * ENNReal.ofReal a := by
    rw [show f j = (D j).indicator (fun _ => (1:ℝ≥0∞)) from rfl,lintegral_indicator (hd j),
      setLIntegral_const,one_mul]
    exact hs j _ (hw j)
  simp_rw [hh]
  rw [ENNReal.tsum_mul_right,show (∑' j, uniform (W j)) = _ from Quad.site_volume ha hE,
    mul_right_comm,←ENNReal.ofReal_mul (inv_pos.mpr ha).le,inv_mul_cancel₀ ha.ne',
    ENNReal.ofReal_one,one_mul]

end Mimics.Coupling
