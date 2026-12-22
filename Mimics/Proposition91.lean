module

public import Mimics.TiltDependent
public import Mimics.TiltSites
public import Mimics.TiltMimic
public import Mimics.KStationary

@[expose] public section
noncomputable section
open MeasureTheory Work2.Model Filter Topology Finset
open scoped ENNReal NNReal
namespace Mimics.Coupling
set_option maxHeartbeats 800000

variable {a B : ℝ}
def calibrated (ha : 0 < a) (B : ℝ) (J : Measure Joint) : Prop :=
  JointLaw J ∧ J.map Prod.fst = uniform ∧ simple J ∧
  (∀ᵐ p ∂J, (grid ha p.1 p.2).Simple) ∧ conditionalMeans a J ∧
  IntensityOne (physical ha J) ∧ Mimic B (physical ha J)

theorem calibration (ha : 0 < a) {J : Measure Joint} (hj : JointLaw J)
    (hu : J.map Prod.fst = uniform) (hs : simple J) (hh : sites a J)
    (hm : Mimic B (physical ha J)) : calibrated ha B J :=
  ⟨hj,hu,hs,hs.mono (fun p h => (grid_simple_iff ha p.1 p.2).mpr h),
    conditional ha hj hs hh,intensity ha hj hs hh,hm⟩

theorem proposition_9_1 (ha : 0 < a) (hb : 0 < B) (hw : a*(1+B) ≤ 1) :
    ∃ (P : Measure Counts) (J : Measure Joint),
      Sampled a P ∧ calibrated ha B (uniform.prod P) ∧ calibrated ha B J ∧
      physical ha J ≠ physical ha (uniform.prod P) ∧
      (physical ha J).map (move a) ≠ physical ha J ∧
      ∀ Q : Measure Counts, IsProbabilityMeasure Q → J ≠ uniform.prod Q := by
  have hu : a < 1 := by nlinarith
  obtain ⟨P,hp,_⟩ := reference a ⟨ha,hu⟩
  let _ := hp.1
  let _ := Alignment.uniform_phase.1
  obtain ⟨c,hc,hn⟩ := annihilator ha hp
  have hstep := not_step_invariant ha hu hp hc hn
  refine ⟨P,tilt c P,hp,?_,?_,?_,hstep,fun Q hq => dependent ⟨ha,hu⟩ hp hc hn Q⟩
  · exact calibration ha ⟨inferInstance,product_phase P⟩
      (by rw [Measure.map_fst_prod,measure_univ,one_smul]) (original_simple hp)
      (original_sites hp) (original_mimic ha hb hw hp)
  · exact calibration ha (tilt_joint hp hc) (uniform_marginal hp hc) (tilted_simple hp c)
      (tilted_sites hp hc) (tilted_mimic ha hb hw hp hc)
  · intro he
    apply hstep
    rw [he]
    simpa only [Measure.map_id] using!
      Quad.field_invariant ha (Binary.reference_stationary hp) a

theorem distinct_tests (ha : 0 < a) (hb : 0 < B) (hw : a*(1+B) ≤ 1) :
    ∃ J : Measure Joint, calibrated ha B J ∧ ¬ HalfTest.KLaw (physical ha J) := by
  obtain ⟨_,J,_,_,hj,_,hs,_⟩ := proposition_9_1 ha hb hw
  refine ⟨J,hj,fun hk => hs ?_⟩
  simpa only [Measure.map_id] using! HalfTest.proposition_9_2 hk a

end Mimics.Coupling
