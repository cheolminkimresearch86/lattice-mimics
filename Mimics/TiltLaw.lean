module

public import Mimics.TiltTest

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

variable {a : ℝ} {P : Measure Counts} (c : Coeff)
def epsilon := (1 + ceiling c)⁻¹
def density (p : Joint) := 1 + epsilon c * jointScore c p
def tilt (P : Measure Counts) := (uniform.prod P).withDensity fun p => ENNReal.ofReal (density c p)

theorem epsilon_pos : 0 < epsilon c := inv_pos.mpr (by linarith [ceiling_nn c])

theorem density_meas : Measurable (density c) :=
  measurable_const.add (measurable_const.mul (joint_meas _))

theorem density_pos (p : Joint) (ht : p.1 ∈ Set.Ico (0:ℝ) 1) : 0 < density c p := by
  have he : epsilon c * (1+ceiling c) = 1 :=
    inv_mul_cancel₀ (show 1+ceiling c ≠ 0 by linarith [ceiling_nn c])
  have hh : -ceiling c ≤ jointScore c p := (abs_le.mp (score_bound c ht p.2)).1
  unfold density
  nlinarith [epsilon_pos c]

theorem tilt_ac (P : Measure Counts) : tilt c P ≪ uniform.prod P :=
  withDensity_absolutelyContinuous _ _

theorem product_phase (P : Measure Counts) [IsProbabilityMeasure P] :
    ∀ᵐ p ∂uniform.prod P, p.1 ∈ Set.Ico (0:ℝ) 1 :=
  Measure.quasiMeasurePreserving_fst.ae Alignment.uniform_phase.2

theorem density_ae (P : Measure Counts) [IsProbabilityMeasure P] :
    ∀ᵐ p ∂uniform.prod P, 0 < density c p :=
  (product_phase P).mono (density_pos c)

theorem density_int (P : Measure Counts) [IsProbabilityMeasure P] :
    Integrable (density c) (uniform.prod P) := by
  let _ := Alignment.uniform_phase.1
  have hi : Integrable (jointScore c) (uniform.prod P) := by
    refine (integrable_const (ceiling c)).mono' (joint_meas c).aestronglyMeasurable ?_
    filter_upwards [joint_bound c (P:=P)] with p hp
    rwa [Complex.norm_real] at hp
  exact (integrable_const _).add (hi.const_mul _)

def slice (P : Measure Counts) (D : Set Counts) (θ : ℝ) :=
  ∫ N in D, density c (θ,N) ∂P

theorem rect (P : Measure Counts) [IsProbabilityMeasure P] {I : Set ℝ} {D : Set Counts}
    (hi : MeasurableSet I) (hd : MeasurableSet D) :
    tilt c P (I ×ˢ D) = ENNReal.ofReal (∫ θ in I, slice c P D θ ∂uniform) := by
  let _ := Alignment.uniform_phase.1
  rw [tilt,withDensity_apply _ (hi.prod hd),←ofReal_integral_eq_lintegral_ofReal
    ((density_int c P).integrableOn) ((ae_restrict_of_ae (density_ae c P)).mono fun _ h => h.le),
    ←Measure.prod_restrict,integral_prod]
  · rfl
  · rw [Measure.prod_restrict]
    exact (density_int c P).integrableOn

theorem rect_real (P : Measure Counts) [IsProbabilityMeasure P] {I : Set ℝ} {D : Set Counts}
    (hi : MeasurableSet I) (hd : MeasurableSet D) :
    (tilt c P).real (I ×ˢ D) = ∫ θ in I, slice c P D θ ∂uniform := by
  rw [Measure.real,rect c P hi hd,ENNReal.toReal_ofReal]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae Alignment.uniform_phase.2] with θ ht
  exact integral_nonneg fun N => (density_pos c (θ,N) ht).le

theorem slice_eq (P : Measure Counts) [IsProbabilityMeasure P] (D : Set Counts)
    {θ : ℝ} (ht : θ ∈ Set.Ico (0:ℝ) 1) :
    slice c P D θ = P.real D + epsilon c * ∫ N in D, score c θ N ∂P := by
  unfold slice density jointScore
  rw [integral_add (integrable_const _) ((section_int c ht).const_mul _),
    integral_const_mul,setIntegral_const,smul_eq_mul,mul_one]

theorem neutral (P : Measure Counts) [IsProbabilityMeasure P] {I : Set ℝ} {D : Set Counts}
    (hi : MeasurableSet I) (hd : MeasurableSet D)
    (hz : ∀ θ ∈ Set.Ico (0:ℝ) 1, (∫ N in D, score c θ N ∂P) = 0) :
    tilt c P (I ×ˢ D) = uniform I * P D := by
  let _ := Alignment.uniform_phase.1
  have he : slice c P D =ᵐ[uniform.restrict I] fun _ => P.real D := by
    filter_upwards [ae_restrict_of_ae Alignment.uniform_phase.2] with θ ht
    rw [slice_eq c P D ht,hz θ ht,mul_zero,add_zero]
  rw [rect c P hi hd,integral_congr_ae he,setIntegral_const,smul_eq_mul,
    ENNReal.ofReal_mul measureReal_nonneg,Measure.real,Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_toReal (measure_ne_top _ _)]

variable {c}
theorem phase_mass (hp : Sampled a P) (hc : balanced P c) {I : Set ℝ} (hi : MeasurableSet I) :
    tilt c P (I ×ˢ Set.univ) = uniform I := by
  let _ := hp.1
  simpa only [measure_univ,mul_one] using neutral c P hi MeasurableSet.univ
    (fun θ ht => by rw [Measure.restrict_univ,score_zero hp hc ht])

theorem tilt_joint (hp : Sampled a P) (hc : balanced P c) : JointLaw (tilt c P) := by
  let _ := hp.1
  let _ := Alignment.uniform_phase.1
  refine ⟨⟨?_⟩,(tilt_ac c P).ae_le (product_phase P)⟩
  simpa using phase_mass hp hc MeasurableSet.univ

theorem uniform_marginal (hp : Sampled a P) (hc : balanced P c) :
    (tilt c P).map Prod.fst = uniform := by
  ext I hi
  rw [Measure.map_apply measurable_fst hi,←phase_mass hp hc hi]
  congr 1
  ext p
  simp

end Mimics.Coupling
