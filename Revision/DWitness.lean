module
public import Revision.DMean
public import Revision.DSlice
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Mimics.Coupling.Derivative
set_option maxHeartbeats 1300000
variable {a B : ℝ} {J : Measure Joint} {P : Measure Counts} {c : Coeff}

theorem full_slab (hj : JointLaw J) {D : Set Counts} (hd : MeasurableSet D) :
    J.map Prod.snd D = J (Ico 0 1 ×ˢ D) := by
  rw [Measure.map_apply measurable_snd hd]
  apply measure_congr
  filter_upwards [hj.2] with p hp
  simp only [mem_preimage,mem_prod,and_iff_right hp]

theorem invariant_counts (ha : 0 < a) (hj : JointLaw J)
    (he : (physical ha J).map (move a) = physical ha J) :
    (J.map Prod.snd).map (shift (-1)) = J.map Prod.snd := by
  let _ := hj.1
  have ht : Measurable (shift (-1)) := (translateIndices (-1)).measurable
  let Q := J.map Prod.snd
  have hQ : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hR : IsProbabilityMeasure (Q.map (shift (-1))) := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have h (D : Set Counts) (hd : MeasurableSet D) (hz : (0:Counts) ∉ D) :
      Q.map (shift (-1)) D = Q D := by
    rw [Measure.map_apply ht hd]
    change J.map Prod.snd (back D) = J.map Prod.snd D
    rw [full_slab hj (back_meas hd),full_slab hj hd,physical_slab ha hj hd hz he 1]
  apply Measure.ext
  intro D hd
  by_cases hz : (0:Counts) ∈ D
  · change Q.map (shift (-1)) D = Q D
    rw [← compl_compl D,prob_compl_eq_one_sub hd.compl,
      prob_compl_eq_one_sub hd.compl,h _ hd.compl (notMem_compl_iff.mpr hz)]
  · exact h D hd hz

theorem independent_counts (hp : Sampled a P) {Q : Measure Counts} [IsProbabilityMeasure Q]
    (hq : tilt c P = uniform.prod Q) : Q.map (shift (-1)) = Q := by
  let _ := hp.1
  apply Measure.ext
  intro D hd
  rw [Measure.map_apply (show Measurable (shift (-1)) from (translateIndices (-1)).measurable) hd]
  have he : Q.real (back D) = Q.real D := by
    exact ((product_slice hq (back_meas hd)) (show (1:ℝ) ∈ Icc 0 1 by simp)).symm.trans
      ((shifted_slice hp c hd).trans (product_slice hq hd (show (0:ℝ) ∈ Icc 0 1 by simp)))
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top Q (back D)) (measure_ne_top Q D)).mp he

theorem count_consequences (ha : a ∈ Ioo (0:ℝ) 1) (hp : Sampled a P)
    (hc : balanced P c) (hn : ∃ S, c S ≠ 0) :
    (physical ha.1 (tilt c P)).map (move a) ≠ physical ha.1 (tilt c P) ∧
    (∀ Q : Measure Counts, IsProbabilityMeasure Q → tilt c P ≠ uniform.prod Q) ∧
    (tilt c P).map Prod.snd ≠ P := by
  have hj := tilt_joint hp hc
  let _ := hj.1
  let _ := Alignment.uniform_phase.1
  have hi : IsProbabilityMeasure ((tilt c P).map Prod.snd) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hne : ((tilt c P).map Prod.snd).map (shift (-1)) ≠ (tilt c P).map Prod.snd :=
    fun he => (physical_contrast ha hp hc hn).2.ne' (delta_zero he)
  refine ⟨fun he => hne (invariant_counts ha.1 hj he),?_,?_⟩
  · intro Q hQ hq
    apply hne
    rw [hq,Measure.map_snd_prod,measure_univ,one_smul]
    exact independent_counts hp hq
  · intro he
    apply hne
    rw [he]
    exact Binary.reference_stationary hp _

/-- Same P, coefficient vector and derivative tilt for every conclusion, without recutting. -/
theorem derivative_witness (ha : 0 < a) (hb : 0 < B) (hw : a*(1+B) ≤ 1) :
    ∃ (P : Measure Counts) (c : Coeff),
      let J := tilt c P
      Sampled a P ∧ balanced P c ∧ (∃ S, c S ≠ 0) ∧
      calibrated ha B (uniform.prod P) ∧ calibrated ha B J ∧
      physical ha J ≠ physical ha (uniform.prod P) ∧
      (physical ha J).map (move a) ≠ physical ha J ∧
      (∀ Q : Measure Counts, IsProbabilityMeasure Q → J ≠ uniform.prod Q) ∧
      J.map Prod.snd ≠ P ∧
      (∫ N, delta c N ∂J.map Prod.snd) = (a*epsilon c)/a * (∫ N, delta c N ^ 2 ∂P) ∧
      0 < ∫ N, delta c N ∂J.map Prod.snd := by
  have hu : a < 1 := by nlinarith
  obtain ⟨P,hp,_⟩ := reference a ⟨ha,hu⟩
  let _ := hp.1
  let _ := Alignment.uniform_phase.1
  obtain ⟨c,hc,hn⟩ := annihilator ha hp
  have hj := tilt_joint hp hc
  have hf := uniform_marginal hp hc
  have h0 := calibration ha ⟨inferInstance,product_phase P⟩
    (by rw [Measure.map_fst_prod,measure_univ,one_smul]) (original_simple hp)
    (original_sites hp) (original_mimic ha hb hw hp)
  have h1 := calibration ha hj hf (tilted_simple hp c) (tilted_sites hp hc)
    (tilted_mimic ha hb hw hp hc)
  obtain ⟨hs,hd,hm⟩ := count_consequences ⟨ha,hu⟩ hp hc hn
  refine ⟨P,c,hp,hc,hn,h0,h1,?_,hs,hd,hm,physical_contrast ⟨ha,hu⟩ hp hc hn⟩
  intro he
  apply hs
  change physical ha (tilt c P) = physical ha (uniform.prod P) at he
  rw [he]
  simpa only [Measure.map_id] using!
    Quad.field_invariant ha (Binary.reference_stationary hp) a

end Mimics.Coupling.Derivative
